# frozen_string_literal: true

require "prism"

module RailsFormal
  # GEN-01.W1 (issue #290): a Prism-only structural adapter for simple RSpec
  # Int/Bool equality aliases.  It never evaluates the input source.  Rewrites
  # preserve line numbers and record every semantic assumption explicitly in
  # the change reason; sites outside the typed Int/Bool domain and matcher
  # sites with state, exception, mock, or block semantics are left untouched
  # and reported as unhandled/excluded.
  module Gen01Matchers
    RAISE_MATCHERS = %i[raise_error raise_exception throw_symbol].freeze
    MOCK_MATCHERS = %i[receive have_received receive_messages receive_message_chain].freeze
    STATE_CHANGE_MATCHERS = %i[
      change have_enqueued_job have_enqueued_mail have_enqueued_sidekiq_job
      have_broadcasted have_broadcasted_to
    ].freeze
    MOCK_SETUP_RECEIVERS = %i[allow allow_any_instance_of expect_any_instance_of].freeze
    SUBJECT_METHODS = %i[subject subject!].freeze
    LITERAL_NODE_NAMES = %w[
      StringNode InterpolatedStringNode SymbolNode NilNode ArrayNode HashNode
      RegularExpressionNode RationalNode ImaginaryNode XStringNode FloatNode
      IntegerNode TrueNode FalseNode
    ].freeze

    module_function

    def normalize(source)
      text = source.to_s
      parsed = Prism.parse(text)
      unless parsed.errors.empty?
        line = parsed.errors.first&.location&.start_line || 1
        return {
          "source" => text,
          "changes" => [],
          "exclusions" => [{ "line" => line, "reason" => parse_error_reason(parsed) }]
        }
      end

      collector = Collector.new(parsed.value, text)
      parsed.value.accept(collector)
      collector.normalize_result
    end

    def classify(source)
      text = source.to_s
      parsed = Prism.parse(text)
      unless parsed.errors.empty?
        line = parsed.errors.first&.location&.start_line || 1
        return [{
          "line" => line,
          "matcher" => "parse_error",
          "reason" => parse_error_reason(parsed)
        }]
      end

      collector = Collector.new(parsed.value, text)
      parsed.value.accept(collector)
      collector.classification_rows
    end

    def parse_error_reason(parsed)
      messages = parsed.errors.map do |error|
        "line #{error.location.start_line}: #{error.message}"
      end
      "parse_error: #{messages.join('; ')}"
    end

    class Collector < Prism::Visitor
      def initialize(root, source)
        super()
        @source = source
        @scopes = [direct_subject?(root.statements)]
        @rewrites = []
        @exclusions = []
        @unhandled = []
        @sequence = 0
      end

      def normalize_result
        rewrites = accepted_rewrites
        rewritten = apply_rewrites(@source, rewrites)
        unless newline_signature(rewritten) == newline_signature(@source)
          return {
            "source" => @source,
            "changes" => [],
            "exclusions" => output_exclusions + [{
              "line" => 1,
              "reason" => "line preservation check failed; no rewrite applied"
            }]
          }
        end

        {
          "source" => rewritten,
          "changes" => rewrites.map do |rewrite|
            {
              "line" => rewrite[:line],
              "original" => rewrite[:original],
              "replacement" => rewrite[:replacement],
              "reason" => rewrite[:reason]
            }
          end,
          "exclusions" => output_exclusions
        }
      end

      def classification_rows
        sorted_unhandled.map do |row|
          {
            "line" => row[:line],
            "matcher" => row[:matcher],
            "reason" => row[:reason]
          }
        end
      end

      def visit_block_node(node)
        inherited = @scopes.last || false
        @scopes.push(inherited || direct_subject?(node.body))
        super
        @scopes.pop
      end

      def visit_call_node(node)
        process_assertion(node) if assertion_root?(node)
        super
      end

      private

      def process_assertion(node)
        verb = node.name
        receiver = node.receiver
        args = call_arguments(node)

        if %i[to not_to to_not].include?(verb)
          if mock_setup_receiver?(receiver)
            matcher_node = args.first
            matcher = matcher_node.is_a?(Prism::CallNode) ? display_matcher_name(matcher_node) : "allow"
            add_unhandled(
              node,
              matcher,
              "mocks: mock setup `#{slice(receiver.location)}.#{verb} ...` does not assert a pure Int/Bool value; not normalized"
            )
            return
          end
          return unless expect_receiver?(receiver) || is_expected_receiver?(receiver)

          mode = expect_receiver?(receiver) ? :expect : :is_expected
          target_node = nil
          receiver_block_form = false
          if mode == :expect
            receiver_args = call_arguments(receiver)
            if !receiver.block.nil?
              receiver_block_form = true
            elsif receiver_args.size == 1
              target_node = receiver_args.first
            else
              add_unhandled(
                node,
                "expect",
                "unsupported expect target shape: expected one target, got #{receiver_args.size}; not normalized"
              )
              return
            end
          elsif !receiver.block.nil? || !call_arguments(receiver).empty?
            add_unhandled(
              node,
              "is_expected",
              "block forms or unsupported `is_expected` shape is not normalized"
            )
            return
          end
        elsif %i[should should_not].include?(verb)
          return if receiver.nil?

          mode = :should
          target_node = receiver
          receiver_block_form = !node.block.nil?
        else
          return
        end

        if args.size != 1 || !args.first.is_a?(Prism::CallNode) || !node.block.nil?
          matcher = args.first.is_a?(Prism::CallNode) ? display_matcher_name(args.first) : "dynamic"
          block_form = receiver_block_form || !node.block.nil?
          reason = if block_form
                     "block forms: expectation or matcher uses a block instead of a pure value matcher; not normalized"
                   else
                     "unsupported matcher shape: expected one matcher call argument, got #{args.size}; not normalized"
                   end
          add_unhandled(node, matcher, reason)
          return
        end

        matcher_node = args.first
        matcher_nodes = matcher_chain_nodes(matcher_node)
        matcher = display_matcher_name(matcher_node)
        block_form = receiver_block_form || !node.block.nil? || matcher_nodes.any? { |n| !n.block.nil? }
        names = matcher_nodes.map(&:name)

        tags = []
        tags << "raises" if names.any? { |name| RAISE_MATCHERS.include?(name) }
        tags << "mocks" if names.any? { |name| MOCK_MATCHERS.include?(name) }
        tags << "state changes" if names.any? { |name| state_change_matcher?(name) }
        tags << "block forms" if block_form

        if tags.any? || !matcher_node.receiver.nil?
          if tags.any?
            detail = if tags.include?("raises")
                       "exception/raise matcher observes control flow and is not Int/Bool equality"
                     elsif tags.include?("mocks")
                       "mock/interaction matcher is not a pure Int/Bool value assertion"
                     elsif tags.include?("state changes")
                       "matcher observes mutation or side effects and is not pure Int/Bool equality"
                     else
                       "block form is not a pure Int/Bool value assertion"
                     end
            reason = "#{tags.join(', ')}: unsupported matcher `#{matcher}` (#{detail}); not normalized"
          else
            reason = "unsupported matcher `#{matcher}`: compound or chained matcher is outside the simple Int/Bool equivalence domain; not normalized"
          end
          add_unhandled(node, matcher, reason)
          return
        end

        matcher_args = call_arguments(matcher_node)
        case matcher_node.name
        when :eq
          unless matcher_args.size == 1
            add_unhandled(
              node,
              "eq",
              "unsupported matcher `eq`: expected one literal Int/Bool argument, got #{matcher_args.size}; not normalized"
            )
            return
          end
          literal_node = matcher_args.first
          unless int_or_bool_literal_node?(literal_node)
            reason = if literal_node.is_a?(Prism::FloatNode)
                       "unsupported matcher `eq`: Float literal `#{literal_source(literal_node)}` is outside the typed Int/Bool domain; not normalized"
                     else
                       "unsupported matcher `eq`: expected value `#{literal_source(literal_node)}` is not a literal Int/Bool; not normalized"
                     end
            add_unhandled(node, "eq", reason)
            return
          end
          alias_kind = :eq
          alias_reason = nil
        when :be
          unless matcher_args.size == 1
            reason = if matcher_args.empty?
                       "unsupported matcher `be`: be without an argument is the truthiness matcher, not Bool equality; not normalized"
                     else
                       "unsupported matcher `be`: expected one literal true/false argument, got #{matcher_args.size}; not normalized"
                     end
            add_unhandled(node, "be", reason)
            return
          end
          literal_node = matcher_args.first
          unless bool_literal_node?(literal_node)
            reason = if concrete_literal?(literal_node)
                       "unsupported matcher `be`: literal `#{literal_source(literal_node)}` is outside typed Bool domain (be identity is safe only for literal true/false); not normalized"
                     else
                       "unsupported matcher `be`: argument must be literal true/false; identity/type semantics of `be` cannot be restricted to the Bool domain; not normalized"
                     end
            add_unhandled(node, "be", reason)
            return
          end
          alias_kind = :be
          alias_reason = "#{slice(matcher_node.location)} -> eq(#{literal_source(literal_node)}) assumption: actual value is in the typed Bool domain (true/false), where identity `be` agrees with `==`; non-Bool objects with custom `==` are outside this assumption"
        when :eql
          unless matcher_args.size == 1
            add_unhandled(
              node,
              "eql",
              "unsupported matcher `eql`: expected one literal Int/Bool argument, got #{matcher_args.size}; not normalized"
            )
            return
          end
          literal_node = matcher_args.first
          unless int_or_bool_literal_node?(literal_node)
            reason = if literal_node.is_a?(Prism::FloatNode)
                       "unsupported matcher `eql`: Float literal `#{literal_source(literal_node)}` cannot be rewritten to eq because eql? differs from == for Float (e.g. 1.eql?(1.0) is false); outside typed Int/Bool domain; not normalized"
                     elsif concrete_literal?(literal_node)
                       "unsupported matcher `eql`: literal `#{literal_source(literal_node)}` is outside the typed Int/Bool domain; not normalized"
                     else
                       "unsupported matcher `eql`: expected value `#{literal_source(literal_node)}` is not a literal Int/Bool, so the typed domain cannot be established; not normalized"
                     end
            add_unhandled(node, "eql", reason)
            return
          end
          alias_kind = :eql
          expected_type = integer_literal_node?(literal_node) ? "Int" : "Bool"
          alias_reason = "eql(#{literal_source(literal_node)}) -> eq(#{literal_source(literal_node)}) assumption: actual value is in the typed #{expected_type} domain; eql? differs from == for Float (1.eql?(1.0) is false) and other coercible values, which are outside the Int/Bool domain"
        else
          add_unhandled(
            node,
            matcher,
            "unsupported matcher `#{matcher_node.name}`: outside the simple Int/Bool equivalence alias domain; not normalized"
          )
          return
        end

        conflict = typed_target_conflict(target_node, literal_node)
        if conflict
          add_unhandled(node, matcher, conflict)
          return
        end

        case mode
        when :expect
          return if alias_kind == :eq

          original = slice(matcher_node.location)
          replacement = "eq(#{literal_source(literal_node)})"
          if original.include?("\n") || original.include?("\r")
            add_unhandled(matcher_node, matcher, "multiline matcher `#{matcher}` cannot be rewritten while preserving line numbers; not normalized")
            return
          end
          add_rewrite(matcher_node, original, replacement, alias_reason)
        when :is_expected
          unless @scopes.last
            add_unhandled(
              node,
              matcher,
              "is_expected requires a resolved subject: no explicit subject declaration in lexical scope; not normalized"
            )
            return
          end
          original = slice(node.location)
          if original.include?("\n") || original.include?("\r")
            add_unhandled(node, matcher, "multiline is_expected cannot be rewritten while preserving line numbers; not normalized")
            return
          end
          reason = "is_expected resolved to expect(subject) assumption: an explicit subject declaration exists in lexical scope and the implicit subject is not dynamically overridden"
          reason = "#{reason}; #{alias_reason}" if alias_kind != :eq && alias_reason
          replacement = "expect(subject).#{verb} eq(#{literal_source(literal_node)})"
          add_rewrite(node, original, replacement, reason)
        when :should
          original = slice(node.location)
          if original.include?("\n") || original.include?("\r")
            add_unhandled(node, matcher, "multiline should cannot be rewritten while preserving line numbers; not normalized")
            return
          end
          new_verb = verb == :should ? "to" : "not_to"
          target_source = slice(receiver.location)
          reason = "legacy should normalized to expect(...).#{new_verb} eq(...) assumption: `#{verb}` is RSpec expectation syntax with the same equality semantics and the receiver expression is preserved"
          reason = "#{reason}; #{alias_reason}" if alias_kind != :eq && alias_reason
          replacement = "expect(#{target_source}).#{new_verb} eq(#{literal_source(literal_node)})"
          add_rewrite(node, original, replacement, reason)
        end
      end

      def add_unhandled(node, matcher, reason)
        line = node.location.start_line
        offset = node.location.start_offset
        sequence = next_sequence
        @unhandled << {
          line: line,
          offset: offset,
          seq: sequence,
          matcher: matcher.to_s,
          reason: reason.to_s
        }
        @exclusions << {
          line: line,
          offset: offset,
          seq: sequence,
          reason: reason.to_s
        }
      end

      def add_rewrite(node, original, replacement, reason)
        @rewrites << {
          start: node.location.start_offset,
          end: node.location.end_offset,
          line: node.location.start_line,
          original: original,
          replacement: replacement,
          reason: reason,
          seq: next_sequence
        }
      end

      def add_exclusion(line, offset, reason)
        @exclusions << {
          line: line,
          offset: offset,
          seq: next_sequence,
          reason: reason
        }
      end

      def accepted_rewrites
        accepted = []
        @rewrites.sort_by { |rewrite| [rewrite[:start], rewrite[:end], rewrite[:seq]] }.each do |rewrite|
          if accepted.any? { |prior| rewrite[:start] < prior[:end] && prior[:start] < rewrite[:end] }
            add_exclusion(rewrite[:line], rewrite[:start], "overlapping rewrite skipped to preserve source structure; not normalized")
            next
          end

          actual = slice_range(rewrite[:start], rewrite[:end])
          if actual != rewrite[:original]
            add_exclusion(rewrite[:line], rewrite[:start], "source span mismatch; not normalized")
            next
          end
          if newline_signature(actual) != newline_signature(rewrite[:replacement])
            add_exclusion(rewrite[:line], rewrite[:start], "rewrite would change line numbers; not normalized")
            next
          end

          accepted << rewrite
        end
        accepted
      end

      def apply_rewrites(text, rewrites)
        out = String.new(encoding: text.encoding)
        cursor = 0
        rewrites.each do |rewrite|
          out << text.byteslice(cursor, rewrite[:start] - cursor)
          out << rewrite[:replacement]
          cursor = rewrite[:end]
        end
        out << text.byteslice(cursor, text.bytesize - cursor)
        out
      end

      def newline_signature(value)
        [value.count("\n"), value.count("\r")]
      end

      def output_exclusions
        sorted = @exclusions.sort_by { |row| [row[:line], row[:offset], row[:seq]] }
        sorted.map { |row| { "line" => row[:line], "reason" => row[:reason] } }
      end

      def sorted_unhandled
        @unhandled.sort_by { |row| [row[:line], row[:offset], row[:seq]] }
      end

      def assertion_root?(node)
        return false unless node.is_a?(Prism::CallNode)

        receiver = node.receiver
        return false if receiver.nil?
        if %i[to not_to to_not].include?(node.name)
          return mock_setup_receiver?(receiver) || expect_receiver?(receiver) || is_expected_receiver?(receiver)
        end

        %i[should should_not].include?(node.name)
      end

      def expect_receiver?(receiver)
        receiver.is_a?(Prism::CallNode) && receiver.name == :expect && receiver.receiver.nil?
      end

      def is_expected_receiver?(receiver)
        receiver.is_a?(Prism::CallNode) && receiver.name == :is_expected && receiver.receiver.nil?
      end

      def mock_setup_receiver?(receiver)
        receiver.is_a?(Prism::CallNode) &&
          receiver.receiver.nil? &&
          MOCK_SETUP_RECEIVERS.include?(receiver.name)
      end

      def call_arguments(node)
        arguments = node.respond_to?(:arguments) ? node.arguments : nil
        return [] unless arguments.is_a?(Prism::ArgumentsNode)

        Array(arguments.arguments)
      end

      def matcher_chain_nodes(node)
        nodes = []
        current = node
        while current.is_a?(Prism::CallNode)
          nodes << current
          current = current.receiver
        end
        nodes
      end

      def display_matcher_name(node)
        nodes = matcher_chain_nodes(node)
        category = nodes.map(&:name).find do |name|
          RAISE_MATCHERS.include?(name) || MOCK_MATCHERS.include?(name) || state_change_matcher?(name)
        end
        (category || nodes.first&.name || "dynamic").to_s
      end

      def state_change_matcher?(name)
        STATE_CHANGE_MATCHERS.include?(name) ||
          name.to_s.start_with?("have_enqueued_", "have_broadcasted")
      end

      def direct_subject?(statements_node)
        return false unless statements_node.is_a?(Prism::StatementsNode)

        Array(statements_node.body).any? do |statement|
          statement.is_a?(Prism::CallNode) &&
            SUBJECT_METHODS.include?(statement.name) &&
            statement.receiver.nil? &&
            !statement.block.nil?
        end
      end

      def integer_literal_node?(node)
        return true if node.is_a?(Prism::IntegerNode)

        node.is_a?(Prism::CallNode) &&
          node.name == :-@ &&
          node.receiver.nil? &&
          node.block.nil? &&
          call_arguments(node).size == 1 &&
          call_arguments(node).first.is_a?(Prism::IntegerNode)
      end

      def bool_literal_node?(node)
        node.is_a?(Prism::TrueNode) || node.is_a?(Prism::FalseNode)
      end

      def int_or_bool_literal_node?(node)
        integer_literal_node?(node) || bool_literal_node?(node)
      end

      def concrete_literal?(node)
        LITERAL_NODE_NAMES.include?(node.class.name.split("::").last)
      end

      def typed_target_conflict(target_node, expected_node)
        return nil if target_node.nil?

        if target_node.is_a?(Prism::FloatNode)
          return "unsupported target domain: Float literal `#{literal_source(target_node)}` is outside the typed Int/Bool domain (eql? differs from == for Float); not normalized"
        end
        if integer_literal_node?(target_node)
          unless integer_literal_node?(expected_node)
            return "unsupported target domain: Integer literal `#{literal_source(target_node)}` conflicts with non-Int expected literal `#{literal_source(expected_node)}`; outside typed Int/Bool domain; not normalized"
          end
          return nil
        end
        if bool_literal_node?(target_node)
          unless bool_literal_node?(expected_node)
            return "unsupported target domain: Bool literal `#{literal_source(target_node)}` conflicts with non-Bool expected literal `#{literal_source(expected_node)}`; outside typed Int/Bool domain; not normalized"
          end
          return nil
        end
        if concrete_literal?(target_node)
          return "unsupported target domain: target literal `#{literal_source(target_node)}` is outside the typed Int/Bool domain; not normalized"
        end

        nil
      end

      def literal_source(node)
        slice(node.location)
      end

      def slice(location)
        slice_range(location.start_offset, location.end_offset)
      end

      def slice_range(start_offset, end_offset)
        @source.byteslice(start_offset, end_offset - start_offset).to_s
      end

      def next_sequence
        @sequence += 1
      end
    end
  end
end
