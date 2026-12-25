# frozen_string_literal: true

require "digest"
require "prism"

module RailsFormal
  # GEN-01.W1 (#290): static Prism extraction for state-transition and exception
  # RSpec examples.  Only standalone, unconditional direct example statements
  # with literal Int/Bool inputs are encoded.  Everything else is reported in
  # the separate exclusions collection (fail closed); target code is never
  # loaded or executed and runtime observations are never used as expectations.
  module GenTransition
    EXAMPLE_CALLS = %i[it specify example].freeze
    SKIPPED_EXAMPLE_CALLS = %i[xit xspecify xexample pending skip].freeze
    NEGATED_VERBS = %i[not_to to_not].freeze
    GROUP_CALLS = %i[describe context feature].freeze
    GATE_KEYS = %w[if unless skip pending].freeze
    CONDITIONAL_NODES = %i[if unless while until for case case_match rescue].freeze
    DEFINITION_NODES = %i[def class module sclass].freeze

    CONSTANT_PATTERN = /\A[A-Z][A-Za-z0-9_]*(?:::[A-Z][A-Za-z0-9_]*)*\z/
    METHOD_PATTERN = /\A[a-zA-Z_][a-zA-Z0-9_]*[!?]?\z/
    OBSERVABLE_PATTERN = /\A[a-zA-Z_][a-zA-Z0-9_]*[!?]?\z/

    module_function

    def extract(source:, path:)
      source_text = source.to_s
      path_text = path.to_s
      digest = Digest::SHA256.hexdigest(source_text)
      parsed = Prism.parse(source_text, filepath: path_text)

      unless parsed.errors.empty?
        line = parsed.errors.first&.location&.start_line || 1
        reason = "parse_error: #{parsed.errors.map(&:message).join('; ')}"
        return {
          "expectations" => [],
          "exclusions" => [{
            "id" => "#{path_text}:L#{line}:exp1",
            "kind" => "unsupported",
            "reason" => reason,
            "line" => line,
            "path" => path_text,
            "source" => line_text(source_text, line),
            "source_sha256" => digest
          }]
        }
      end

      collector = Collector.new(source: source_text, path: path_text, source_sha256: digest)
      parsed.value.accept(collector)
      {
        "expectations" => collector.expectations,
        "exclusions" => collector.exclusions
      }
    end

    def line_text(source, line)
      line_source = source.lines[line - 1]
      line_source ? line_source.chomp : ""
    end

    class Collector < Prism::Visitor
      attr_reader :expectations, :exclusions

      def initialize(source:, path:, source_sha256:)
        super()
        @source = source
        @path = path
        @source_sha256 = source_sha256
        @examples = []
        @expectations = []
        @exclusions = []
        @example_counter = 0
        @expectation_counter = 0
        @conditional_depth = 0
      end

      def visit_call_node(node)
        if example_definition_call?(node)
          visit_example(node)
          return
        end

        if node.block && (!group_call?(node) || gated_metadata?(node))
          with_conditional_depth { super }
          return
        end

        if assertion_root?(node)
          process_assertion(node)
          return
        end

        super
      end

      CONDITIONAL_NODES.each do |kind|
        define_method("visit_#{kind}_node") do |node|
          with_conditional_depth { super(node) }
        end
      end

      DEFINITION_NODES.each do |kind|
        define_method("visit_#{kind}_node") do |node|
          with_conditional_depth { super(node) }
        end
      end

      private

      def with_conditional_depth
        @conditional_depth += 1
        yield
      ensure
        @conditional_depth -= 1
      end

      def example_definition_call?(node)
        node.is_a?(Prism::CallNode) &&
          node.receiver.nil? &&
          (EXAMPLE_CALLS + SKIPPED_EXAMPLE_CALLS).include?(node.name) &&
          node.block.is_a?(Prism::BlockNode)
      end

      def group_call?(node)
        node.is_a?(Prism::CallNode) && GROUP_CALLS.include?(node.name)
      end

      def assertion_root?(node)
        return false unless node.is_a?(Prism::CallNode)

        if %i[to not_to to_not].include?(node.name)
          receiver = node.receiver
          receiver.is_a?(Prism::CallNode) &&
            %i[expect is_expected].include?(receiver.name) &&
            receiver.receiver.nil?
        elsif %i[should should_not].include?(node.name)
          !node.receiver.nil?
        else
          false
        end
      end

      def visit_example(node)
        @example_counter += 1
        line = node.location.start_line
        body = node.block.body
        statements = body.is_a?(Prism::StatementsNode) ? body.body : []
        frame = {
          "id" => "#{@path}:L#{line}:ex#{@example_counter}",
          "line" => line,
          "statements" => statements,
          "conditional" => @conditional_depth.positive?,
          "metadata_gate" => gated_metadata?(node),
          "skipped" => !EXAMPLE_CALLS.include?(node.name) || pending_or_skip_call?(node.block)
        }
        @examples.push(frame)
        begin
          body&.accept(self)
        ensure
          @examples.pop
        end
      end

      def gated_metadata?(node)
        args = node.arguments ? node.arguments.arguments : []
        args.any? do |arg|
          if arg.is_a?(Prism::SymbolNode)
            GATE_KEYS.include?(arg.unescaped.to_s)
          elsif arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode)
            arg.elements.any? do |element|
              next true unless element.respond_to?(:key) && element.key

              key = metadata_key_name(element.key)
              key.nil? || GATE_KEYS.include?(key)
            end
          else
            false
          end
        end
      end

      def metadata_key_name(node)
        case node
        when Prism::SymbolNode, Prism::StringNode
          node.unescaped.to_s
        end
      end

      def pending_or_skip_call?(block)
        stack = [block]
        until stack.empty?
          current = stack.pop
          if current.is_a?(Prism::CallNode) && current.receiver.nil? &&
             %i[pending skip].include?(current.name)
            return true
          end
          stack.concat(current.compact_child_nodes)
        end
        false
      end

      def process_assertion(node)
        @expectation_counter += 1
        line = node.location.start_line
        id = "#{@path}:L#{line}:exp#{@expectation_counter}"
        frame = @examples.last

        unless frame
          exclude(id, node, "unsupported", "expectation is not a standalone direct example statement")
          return
        end
        if frame["metadata_gate"]
          exclude(id, node, "unsupported", "execution depends on metadata gate", frame)
          return
        end
        if frame["skipped"]
          exclude(id, node, "not_executed", "example is pending or skipped", frame)
          return
        end
        unless frame["statements"].include?(node)
          exclude(id, node, "unsupported", "expectation is not a standalone direct example statement", frame)
          return
        end
        if frame["conditional"] || @conditional_depth.positive?
          exclude(id, node, "unsupported", "execution depends on metadata or control flow", frame)
          return
        end

        unless node.name == :to || NEGATED_VERBS.include?(node.name)
          exclude(id, node, "unsupported", "unsupported expectation verb `#{node.name}`", frame)
          return
        end
        positive = node.name == :to

        unless node.block.nil? && node.arguments && node.arguments.arguments.one?
          exclude(id, node, "unsupported", "unsupported expectation shape: expected one matcher argument and no block", frame)
          return
        end

        expect_call = node.receiver
        unless expect_call.is_a?(Prism::CallNode) && expect_call.name == :expect && expect_call.receiver.nil?
          exclude(id, node, "unsupported", "unsupported expect receiver: only expect { ... } is extracted", frame)
          return
        end
        unless expect_call.arguments.nil? || expect_call.arguments.arguments.empty?
          exclude(id, node, "unsupported", "unsupported expect arguments: block form takes no arguments", frame)
          return
        end
        expect_block = expect_call.block
        unless expect_block.is_a?(Prism::BlockNode) && expect_block.parameters.nil?
          exclude(id, node, "unsupported", "unsupported expect shape: a parameterless block is required", frame)
          return
        end
        block_body = expect_block.body
        unless block_body.is_a?(Prism::StatementsNode) && block_body.body.one?
          exclude(id, node, "unsupported", "unsupported expect block: exactly one direct target call is required", frame)
          return
        end

        target_node = block_body.body.first
        unless target_node.is_a?(Prism::CallNode) && target_node.block.nil?
          exclude(id, node, "unsupported", "unsupported target: expected Class.method(literal args)", frame)
          return
        end
        receiver_text = constant_path_text(target_node.receiver)
        method_name = target_node.name.to_s
        unless receiver_text && CONSTANT_PATTERN.match?(receiver_text)
          exclude(id, node, "unsupported", "unsupported target receiver: a static constant path is required", frame)
          return
        end
        unless METHOD_PATTERN.match?(method_name)
          exclude(id, node, "unsupported", "unsupported target method `#{method_name}`", frame)
          return
        end

        input_args = []
        target_args = target_node.arguments ? target_node.arguments.arguments : []
        target_args.each do |arg|
          ok, value = literal_value(arg)
          unless ok && (value.is_a?(Integer) || value == true || value == false)
            exclude(id, node, "unsupported", "unsupported target argument: literal Int or Bool required", frame)
            return
          end
          input_args << value
        end

        base_target = "#{receiver_text}.#{method_name}"
        matcher_node = node.arguments.arguments.first
        unless matcher_node.is_a?(Prism::CallNode)
          exclude(id, node, "unsupported", "unsupported matcher shape", frame)
          return
        end

        if change_chain_root(matcher_node)
          unless positive
            exclude(id, node, "unsupported", "unsupported negated change matcher; only .to change is extracted", frame)
            return
          end
          ok, parsed = parse_change(matcher_node)
          unless ok
            exclude(id, node, "unsupported", parsed, frame)
            return
          end
          input_extra = parsed.fetch("input_extra")
          input = input_extra.nil? ? input_args : [input_extra, *input_args]
          observable = parsed.fetch("observable")
          add_expectation(
            id: id,
            frame: frame,
            line: line,
            target: "#{base_target}#change(#{observable}).#{parsed.fetch('modifier')}",
            input: input,
            expected: parsed.fetch("expected"),
            positive: positive,
            matcher: "change",
            semantics: "change_#{parsed.fetch('modifier')}",
            observable: observable
          )
          return
        end

        if matcher_node.name == :raise_error && matcher_node.receiver.nil?
          ok, parsed = parse_raise_error(matcher_node)
          unless ok
            exclude(id, node, "unsupported", parsed, frame)
            return
          end
          exception = parsed.fetch("exception")
          observable = exception || "Exception"
          target = exception ? "#{base_target}#raise_error(#{exception})" : "#{base_target}#raise_error"
          add_expectation(
            id: id,
            frame: frame,
            line: line,
            target: target,
            input: input_args,
            expected: true,
            positive: positive,
            matcher: "raise_error",
            semantics: "raise_error",
            observable: observable
          )
          return
        end

        matcher_name = matcher_node.respond_to?(:name) ? matcher_node.name : "unknown"
        exclude(id, node, "unsupported", "unsupported matcher `#{matcher_name}`", frame)
      end

      def change_chain_root(node)
        current = node
        while current.is_a?(Prism::CallNode)
          return current if current.receiver.nil? && current.name == :change

          current = current.receiver
        end
        nil
      end

      def parse_change(matcher_node)
        if matcher_node.name == :by &&
           matcher_node.receiver.is_a?(Prism::CallNode) &&
           matcher_node.receiver.name == :change &&
           matcher_node.receiver.receiver.nil?
          change_node = matcher_node.receiver
          return [false, "unsupported change matcher: block is not allowed"] unless matcher_node.block.nil? && change_node.block.nil?

          delta_node = one_argument(matcher_node)
          return [false, "unsupported change matcher: by expects one literal Int argument"] unless delta_node

          delta_ok, delta = literal_value(delta_node)
          unless delta_ok && delta.is_a?(Integer)
            return [false, "unsupported change matcher: by argument must be a literal Int"]
          end

          observable_ok, observable_or_reason = parse_change_observable(change_node)
          return [false, observable_or_reason] unless observable_ok

          return [true, {
            "modifier" => "by",
            "observable" => observable_or_reason,
            "input_extra" => nil,
            "expected" => delta
          }]
        end

        if matcher_node.name == :to &&
           matcher_node.receiver.is_a?(Prism::CallNode) &&
           matcher_node.receiver.name == :from &&
           matcher_node.receiver.receiver.is_a?(Prism::CallNode) &&
           matcher_node.receiver.receiver.name == :change &&
           matcher_node.receiver.receiver.receiver.nil?
          from_node = matcher_node.receiver
          change_node = from_node.receiver
          if !matcher_node.block.nil? || !from_node.block.nil? || !change_node.block.nil?
            return [false, "unsupported change matcher: block is not allowed"]
          end

          before_node = one_argument(from_node)
          after_node = one_argument(matcher_node)
          unless before_node && after_node
            return [false, "unsupported change matcher: from/to each expect one literal Int argument"]
          end

          before_ok, before = literal_value(before_node)
          after_ok, after = literal_value(after_node)
          unless before_ok && before.is_a?(Integer) && after_ok && after.is_a?(Integer)
            return [false, "unsupported change matcher: from/to arguments must be literal Int"]
          end

          observable_ok, observable_or_reason = parse_change_observable(change_node)
          return [false, observable_or_reason] unless observable_ok

          return [true, {
            "modifier" => "from_to",
            "observable" => observable_or_reason,
            "input_extra" => before,
            "expected" => after
          }]
        end

        [false, "unsupported change matcher form: only .from(Int).to(Int) or .by(Int) is extracted"]
      end

      def parse_change_observable(change_node)
        args = change_node.arguments ? change_node.arguments.arguments : []
        unless args.length == 2
          return [false, "unsupported change observable: expected change(Constant, :symbol)"]
        end

        constant = constant_path_text(args.first)
        unless constant && CONSTANT_PATTERN.match?(constant)
          return [false, "unsupported change observable: static constant path required"]
        end
        symbol = args.last
        unless symbol.is_a?(Prism::SymbolNode)
          return [false, "unsupported change observable: literal symbol required"]
        end

        name = symbol.unescaped.to_s
        unless OBSERVABLE_PATTERN.match?(name)
          return [false, "unsupported change observable symbol `#{name}`"]
        end
        [true, "#{constant}.#{name}"]
      end

      def parse_raise_error(matcher_node)
        return [false, "unsupported raise_error matcher: block is not allowed"] unless matcher_node.block.nil?

        args = matcher_node.arguments ? matcher_node.arguments.arguments : []
        return [true, { "exception" => nil }] if args.empty?
        unless args.one?
          return [false, "unsupported raise_error matcher: only one literal exception class is supported"]
        end

        exception = constant_path_text(args.first)
        unless exception && CONSTANT_PATTERN.match?(exception)
          return [false, "unsupported raise_error argument: static exception class required"]
        end
        [true, { "exception" => exception }]
      end

      def one_argument(call_node)
        args = call_node.arguments ? call_node.arguments.arguments : []
        args.one? ? args.first : nil
      end

      def literal_value(node)
        case node
        when Prism::IntegerNode
          [true, node.value]
        when Prism::TrueNode
          [true, true]
        when Prism::FalseNode
          [true, false]
        when Prism::CallNode
          if node.name == :-@ && node.receiver.is_a?(Prism::IntegerNode) &&
             node.block.nil? && (node.arguments.nil? || node.arguments.arguments.empty?)
            [true, -node.receiver.value]
          else
            [false, nil]
          end
        else
          [false, nil]
        end
      end

      def constant_path_text(node)
        case node
        when Prism::ConstantReadNode
          node.name.to_s
        when Prism::ConstantPathNode
          name = node.name.to_s
          parent = node.parent
          return name if parent.nil?

          prefix = constant_path_text(parent)
          prefix ? "#{prefix}::#{name}" : nil
        else
          nil
        end
      end

      def add_expectation(id:, frame:, line:, target:, input:, expected:, positive:,
                          matcher:, semantics:, observable:)
        @expectations << {
          "id" => id,
          "example_id" => frame.fetch("id"),
          "target" => target,
          "input" => input,
          "expected" => expected,
          "positive" => positive,
          "line" => line,
          "path" => @path,
          "source" => GenTransition.line_text(@source, line),
          "source_sha256" => @source_sha256,
          "polarity" => positive ? "to" : "not_to",
          "matcher" => matcher,
          "semantics" => semantics,
          "observable" => observable
        }
      end

      def exclude(id, node, kind, reason, frame = nil)
        line = node.location.start_line
        row = {
          "id" => id,
          "kind" => kind,
          "reason" => reason,
          "line" => line,
          "path" => @path,
          "source" => GenTransition.line_text(@source, line),
          "source_sha256" => @source_sha256
        }
        row["example_id"] = frame.fetch("id") if frame
        @exclusions << row
      end
    end
  end
end
