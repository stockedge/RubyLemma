# frozen_string_literal: true

require "digest"
require "prism"
require_relative "gen01"

module RailsFormal
  # GEN-01.W1 (#290): static Prism extraction of RSpec integer relation
  # expectations.  Gen01 is reused as the execution/control-flow guard after
  # rewriting each relation matcher to an eq(sentinel) call; source lines are
  # preserved and the original relation metadata is restored from the AST.
  module GenRelations
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gen_relations_expectation_ir"
    EXAMPLE_CALLS = %i[it specify example xit xspecify xexample].freeze
    COMPARISONS = { :> => "gt", :>= => "ge", :< => "lt", :<= => "le" }.freeze
    PREDICATES = { be_positive: "gt", be_negative: "lt", be_zero: "eq" }.freeze

    module_function

    def extract(source:, path:)
      text = source.to_s
      path_text = path.to_s
      digest = Digest::SHA256.hexdigest(text)
      parsed = Prism.parse(text, filepath: path_text)
      unless parsed.errors.empty?
        reason = "parse_error: #{parsed.errors.map(&:message).join('; ')}"
        exclusion = {
          "id" => "#{path_text}:parse_error", "kind" => "unsupported", "reason" => reason,
          "line" => parsed.errors.first&.location&.start_line || 1,
          "path" => path_text, "source_sha256" => digest
        }
        return build_result(path_text, digest, [], [exclusion], "blocked")
      end

      collector = Collector.new
      parsed.value.accept(collector)
      candidates = collector.candidates.sort_by { |c| c[:start] }
      rewritable = assign_sentinels(candidates, collector.integer_values)
      rewritten = rewrite(text, rewritable)
      gen = RailsFormal::Gen01.extract(source: rewritten, path: path_text)
      by_sentinel = rewritable.to_h { |c| [c[:sentinel], c] }
      expectations = []
      exclusions = []

      gen["expectations"].each do |row|
        candidate = by_sentinel.delete(row["expected"])
        if candidate.nil?
          exclusions << row_exclusion(row, "unsupported matcher `eq`: outside the GenRelations relation domain")
        elsif candidate[:invalid_reason]
          exclusions << row_exclusion(row, candidate[:invalid_reason])
        elsif candidate[:example_reason]
          exclusions << row_exclusion(row, candidate[:example_reason])
        else
          expectations << {
            **row,
            "expected" => candidate[:expected],
            "relation" => candidate[:relation],
            "upper" => candidate[:upper],
            "path" => path_text,
            "source_sha256" => digest
          }
        end
      end

      gen["exclusions"].each do |exclusion|
        exclusions << exclusion.merge("path" => path_text, "source_sha256" => digest)
      end
      exclusions = exclusions.each_with_index.sort_by { |row, i| [row["line"].to_i, i] }.map(&:first)
      status = if exclusions.empty? then "extracted"
               elsif expectations.empty? then "blocked"
               else "partial"
               end
      build_result(path_text, digest, expectations, exclusions, status)
    end

    def assign_sentinels(candidates, integer_values)
      used = integer_values.to_h { |v| [v, true] }
      next_sentinel = -1_000_000_007
      rewritable = []
      candidates.each do |candidate|
        slice = candidate[:slice]
        next if slice.include?("\n") || slice.include?("\r")

        next_sentinel -= 1 while used[next_sentinel]
        used[next_sentinel] = true
        candidate[:sentinel] = next_sentinel
        rewritable << candidate
      end
      rewritable
    end

    def rewrite(source, candidates)
      bytes = source.b
      out = +"".b
      cursor = 0
      candidates.sort_by { |c| c[:start] }.each do |candidate|
        out << bytes.byteslice(cursor, candidate[:start] - cursor).to_s
        out << "eq(#{candidate[:sentinel]})".b
        cursor = candidate[:end]
      end
      out << bytes.byteslice(cursor, bytes.bytesize - cursor).to_s
      result = out.force_encoding(source.encoding)
      Prism.parse(result).errors.empty? ? result : source
    end

    def row_exclusion(row, reason)
      { "id" => row["id"], "kind" => "unsupported", "reason" => reason, "line" => row["line"],
        "path" => row["path"], "source_sha256" => row["source_sha256"], "source" => row["target"].to_s }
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

    def call_args(node)
      node.arguments ? node.arguments.arguments : []
    end

    def invalid_spec(reason)
      { relation: nil, expected: nil, upper: nil, invalid_reason: reason }
    end

    def classify_relation(matcher)
      return nil unless matcher.is_a?(Prism::CallNode)

      name = matcher.name
      receiver = matcher.receiver
      if receiver.nil? && PREDICATES.key?(name)
        unless call_args(matcher).empty? && matcher.block.nil?
          return invalid_spec("unsupported relation matcher `#{name}`: expected no arguments or block")
        end
        return { relation: PREDICATES.fetch(name), expected: 0, upper: nil, invalid_reason: nil }
      end
      if receiver.is_a?(Prism::CallNode) && receiver.receiver.nil? && receiver.name == :be &&
         COMPARISONS.key?(name)
        unless matcher.block.nil? && receiver.block.nil? && call_args(receiver).empty? &&
               call_args(matcher).length == 1
          return invalid_spec("unsupported relation matcher `be #{name}` shape")
        end
        bound = call_args(matcher).first
        unless bound.is_a?(Prism::IntegerNode)
          return invalid_spec("relation bound is not an integer literal (dynamic or unsupported form)")
        end
        return { relation: COMPARISONS.fetch(name), expected: bound.value, upper: nil, invalid_reason: nil }
      end
      if receiver.is_a?(Prism::CallNode) && receiver.receiver.nil? && receiver.name == :be_between &&
         %i[inclusive exclusive].include?(name)
        unless matcher.block.nil? && receiver.block.nil? && call_args(matcher).empty? &&
               call_args(receiver).length == 2
          return invalid_spec("unsupported relation matcher `be_between(...).#{name}` shape")
        end
        bounds = call_args(receiver)
        unless bounds.all? { |node| node.is_a?(Prism::IntegerNode) }
          return invalid_spec("be_between bounds are not integer literals (dynamic or unsupported form)")
        end
        relation = name == :inclusive ? "between_inclusive" : "between_exclusive"
        return { relation: relation, expected: bounds[0].value, upper: bounds[1].value, invalid_reason: nil }
      end
      if receiver.nil? && %i[be be_between].include?(name)
        return invalid_spec("unsupported relation matcher `#{name}` shape")
      end
      nil
    end

    class Collector < Prism::Visitor
      attr_reader :candidates, :integer_values

      def initialize
        super()
        @candidates = []
        @integer_values = []
        @examples = []
      end

      def visit_integer_node(node)
        @integer_values << node.value
        super
      end

      def visit_call_node(node)
        if example_definition?(node)
          @examples.push({ name: node.name, receiver_nil: node.receiver.nil? })
          begin
            super
          ensure
            @examples.pop
          end
          return
        end
        if %i[to not_to to_not].include?(node.name) && expect_receiver?(node.receiver)
          record_candidate(node)
        end
        super
      end

      private

      def example_definition?(node)
        EXAMPLE_CALLS.include?(node.name) && node.block.is_a?(Prism::BlockNode)
      end

      def expect_receiver?(receiver)
        receiver.is_a?(Prism::CallNode) && receiver.name == :expect && receiver.receiver.nil?
      end

      def record_candidate(to_node)
        args = to_node.arguments ? to_node.arguments.arguments : []
        return unless args.length == 1 && to_node.block.nil?

        matcher = args.first
        spec = RailsFormal::GenRelations.classify_relation(matcher)
        return unless spec

        @candidates << spec.merge(
          start: matcher.location.start_offset,
          end: matcher.location.end_offset,
          slice: matcher.location.slice,
          example_reason: example_reason
        )
      end

      def example_reason
        return "expectation is outside a direct unconditional standalone `it`" if @examples.empty?
        return "expectation is nested inside another example" if @examples.length > 1

        example = @examples.last
        if example[:name] != :it || !example[:receiver_nil]
          "example must be a direct unconditional standalone `it`"
        end
      end
    end
  end
end
