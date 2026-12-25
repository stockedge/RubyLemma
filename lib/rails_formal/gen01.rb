# frozen_string_literal: true

require "digest"
require "prism"
require_relative "rspec_expectation_extractor"

module RailsFormal
  # GEN-01.W1: statically extract supported RSpec `eq` expectations into the
  # source-bound Evidence IR subset E.  Expected values come only from the
  # source AST; runtime observations are never accepted as an input here and
  # therefore cannot overwrite an expectation.  Unsupported or not-executed
  # assertions are isolated in the separate `exclusions` collection.
  module Gen01
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gen01_expectation_ir"
    EXAMPLE_CALLS = %i[it specify example].freeze
    SKIPPED_EXAMPLE_CALLS = %i[xit xspecify xexample pending skip].freeze
    NEGATED_VERBS = %i[not_to to_not].freeze

    module_function

    # Only typed literals and local indices enter Lean syntax, never source identifiers.
    def propositions(rows)
      raise ArgumentError, "empty or mixed target" unless rows.map { |r| r.fetch("target") }.uniq.one?
      ids = rows.map { |r| r.fetch("id") }
      raise ArgumentError, "duplicate expectation" unless ids.uniq.size == rows.size

      signature = nil
      definitions = rows.each_with_index.map do |row, i|
        arguments = row.fetch("input")
        raise ArgumentError, "expected unary input" unless arguments.is_a?(Array) && arguments.size == 1
        x, y = arguments.first, row.fetch("expected")
        types = [x, y].map do |v|
          raise ArgumentError, "nonliteral" unless literal_primitive?(v)
          v.is_a?(Integer) ? "Int" : "Bool"
        end
        signature ||= types.join(" → ")
        raise ArgumentError, "mixed signature" unless signature == types.join(" → ")
        op = { true => "=", false => "≠" }.fetch(row.fetch("positive"))
        "def T_#{i} (f : #{signature}) : Prop := f (#{x}) #{op} (#{y})"
      end
      conjunction = rows.each_index.map { |i| "T_#{i} f" }.join(" ∧ ")
      definitions.push("def OriginalRSpec (f : #{signature}) : Prop := #{conjunction}").join("\n") + "\n"
    end

    def extract(source:, path:, &extension)
      source_text = source.to_s
      path_text = path.to_s
      digest = Digest::SHA256.hexdigest(source_text)
      parsed = Prism.parse(source_text, filepath: path_text)

      unless parsed.errors.empty?
        reasons = parsed.errors.map(&:message)
        exclusion = {
          "id" => "#{path_text}:parse_error",
          "kind" => "unsupported",
          "reason" => "parse_error: #{reasons.join('; ')}",
          "line" => parsed.errors.first&.location&.start_line || 1,
          "path" => path_text,
          "source_sha256" => digest
        }
        return build_result(path_text, digest, [], [exclusion], "blocked")
      end

      collector = Collector.new(path: path_text, source_sha256: digest, &extension)
      parsed.value.accept(collector)
      status = if collector.exclusions.empty?
                 "extracted"
               elsif collector.expectations.empty?
                 "blocked"
               else
                 "partial"
               end
      build_result(path_text, digest, collector.expectations, collector.exclusions, status)
    end

    def build_result(path, digest, expectations, exclusions, status)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "path" => path,
        "source_sha256" => digest,
        "expectations" => expectations,
        "exclusions" => exclusions,
        "counts" => {
          "expectations" => expectations.length,
          "exclusions" => exclusions.length,
          "extracted" => expectations.length,
          "unsupported" => exclusions.count { |row| row["kind"] == "unsupported" },
          "not_executed" => exclusions.count { |row| row["kind"] == "not_executed" }
        },
        "status" => status
      }
    end

    def literal_primitive?(value)
      value.is_a?(Integer) || value.is_a?(TrueClass) || value.is_a?(FalseClass)
    end

    # Minimal AST collector for the W1 domain: direct `expect(call).to eq(x)`
    # and `.not_to eq(x)` where x and all call arguments are integer/boolean
    # literals.  Every other assertion is an explicit exclusion.
    class Collector < Prism::Visitor
      attr_reader :expectations, :exclusions

      def initialize(path:, source_sha256:, &extension)
        @extension = extension
        super()
        @path = path
        @source_sha256 = source_sha256
        @examples = []
        @example_counter = 0
        @expectation_counter = 0
        @conditional_depth = 0
        @expectations = []
        @exclusions = []
      end

      %i[if unless while until for case case_match rescue].each do |kind|
        define_method("visit_#{kind}_node") do |node|
          @conditional_depth += 1
          super(node)
        ensure
          @conditional_depth -= 1
        end
      end

      def gated?(node)
        Array(node.arguments&.arguments).grep(Prism::KeywordHashNode).any? do |h|
          h.elements.any? { |a| !a.respond_to?(:key) || %w[if unless skip pending].include?(a.key.slice.delete(":")) }
        end
      end

      def visit_call_node(node)
        if %i[include_examples include_context it_behaves_like shared_examples shared_context
              shared_examples_for before around after let!].include?(node.name) ||
           %i[should should_not is_expected].include?(node.name)
          unmodeled(node, "unsupported RSpec construct: #{node.name}")
          return
        end
        if node.block && !example_call?(node)
          guarded = !%i[describe context feature].include?(node.name) || gated?(node)
          @conditional_depth += 1 if guarded
          super
          @conditional_depth -= 1 if guarded
          return
        end
        if example_call?(node) && node.block.is_a?(Prism::BlockNode)
          @example_counter += 1
          before = @expectation_counter
          @examples.push(
            "statements" => node.block.body.is_a?(Prism::StatementsNode) ? node.block.body.body : [],
            "conditional" => @conditional_depth.positive? || gated?(node),
            "id" => "#{@path}:L#{node.location.start_line}:ex#{@example_counter}",
            "line" => node.location.start_line,
            "skipped" => !EXAMPLE_CALLS.include?(node.name) ||
              RSpecExpectationExtractor.call_named_present?(node.block, %i[pending skip])
          )
          node.block.accept(self)
          unmodeled(node, "no direct expectation in example") if @expectation_counter == before
          @examples.pop
          return
        end

        if expectation_verb?(node) && expect_receiver?(node.receiver)
          record_expectation(node)
          return
        end

        super
      end

      private

      def unmodeled(node, reason)
        @expectation_counter += 1
        line = node.location.start_line
        exclude("#{@path}:L#{line}:exp#{@expectation_counter}", line, "unsupported", reason, node)
      end

      def example_call?(node)
        (EXAMPLE_CALLS + SKIPPED_EXAMPLE_CALLS).include?(node.name)
      end

      def expectation_verb?(node)
        node.name == :to || NEGATED_VERBS.include?(node.name)
      end

      def expect_receiver?(node)
        node.is_a?(Prism::CallNode) && node.name == :expect && node.receiver.nil?
      end

      def current_example
        @examples.last
      end

      def record_expectation(to_node)
        @expectation_counter += 1
        line = to_node.location.start_line
        id = "#{@path}:L#{line}:exp#{@expectation_counter}"
        example = current_example
        positive = to_node.name == :to
        polarity = positive ? "to" : "not_to"

        if example && example["skipped"]
          exclude(id, line, "not_executed", "example is pending or skipped", to_node)
          return
        end

        unless example && !example["conditional"] && example["statements"].include?(to_node)
          exclude(id, line, "unsupported", "execution depends on metadata or control flow", to_node)
          return
        end

        if @extension && (extra = @extension.call(to_node, example.fetch("statements")))
          rows = extra.is_a?(Array) ? extra : [extra]
          rows.each_with_index do |row, index|
            row_id = rows.one? ? id : "#{id}:part#{index}"
            @expectations << row.merge("id"=>row_id, "example_id"=>example.fetch("id"),
              "path"=>@path, "line"=>line, "source_sha256"=>@source_sha256, "positive"=>row.fetch("positive",positive),
              "polarity"=>polarity, "extended"=>true)
          end
          return
        end
        expect_node = to_node.receiver
        expect_args = expect_node.arguments&.arguments || []
        target = expect_node.arguments&.arguments&.first
        matcher = to_node.arguments&.arguments&.first

        unless expect_args.one? && target.is_a?(Prism::CallNode) && target.block.nil? &&
               expect_node.block.nil? && to_node.arguments&.arguments&.one? &&
               to_node.block.nil?
          exclude(id, line, "unsupported", "expect shape or target block is outside the W1 function-call domain", to_node)
          return
        end

        unless matcher.is_a?(Prism::CallNode) && matcher.name == :eq && matcher.receiver.nil? &&
               matcher.block.nil? && (matcher.arguments&.arguments || []).one?
          matcher_name = matcher.is_a?(Prism::CallNode) ? matcher.name.to_s : "unknown"
          exclude(id, line, "unsupported", "unsupported matcher `#{matcher_name}` (W1 supports literal eq only)", to_node)
          return
        end

        expected_node = matcher.arguments.arguments.first
        expected_ok, expected = RSpecExpectationExtractor.extract_literal(expected_node)
        unless expected_ok && RailsFormal::Gen01.literal_primitive?(expected)
          exclude(id, line, "unsupported", "expected value is not an integer or boolean literal", to_node)
          return
        end

        operation = RSpecExpectationExtractor.extract_operation(target)
        args = Array(operation["args"])
        unless operation["method"].is_a?(String) && !operation["method"].empty? &&
               operation["all_args_literal"] && args.all? { |arg| RailsFormal::Gen01.literal_primitive?(arg) }
          exclude(id, line, "unsupported", "target arguments are not integer or boolean literals", to_node)
          return
        end

        receiver = operation["receiver"]
        target_name = receiver && !receiver.empty? ? "#{receiver}.#{operation['method']}" : operation["method"]
        row = {
          "id" => id,
          "target" => target_name,
          "input" => args,
          "expected" => expected,
          "positive" => positive,
          "line" => line,
          "path" => @path,
          "source_sha256" => @source_sha256
        }
        row["example_id"] = example["id"] if example
        row["polarity"] = polarity
        @expectations << row
      end

      def exclude(id, line, kind, reason, node)
        @exclusions << {
          "id" => id,
          "kind" => kind,
          "reason" => reason,
          "line" => line,
          "path" => @path,
          "source_sha256" => @source_sha256,
          "source" => node.location.slice.lines.first.to_s.strip[0, 200]
        }
      end
    end
  end
end
