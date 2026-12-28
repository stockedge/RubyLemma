# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W173 / Capability 2: scoped RSpec expectation extraction.
  #
  # The extractor is deliberately total only on a closed DSL subset:
  # nested describe/context scopes, literal let bindings and overrides,
  # literal subject bindings, one expectation per it example, to/not_to,
  # eq/be_between/include/raise_error and compound and/or matchers.
  #
  # Anything outside that subset fails closed as "unknown". Extracted
  # expectations are checked against a real isolated RSpec 3.13 process
  # through a live trace formatter, and the resulting AST-to-trace
  # correspondence is certified with Lean through GenAudit.verify.
  module CapRspecExtraction
    KIND = "rails_formal_cap_rspec_extraction"
    WORK_ID = "W173"
    CAPABILITY = "C2"

    UNKNOWN_BOUNDARIES = {
      "arbitrary_rspec_dsl_metaprogramming" => "unknown",
      "open_world_monkey_patching" => "unknown",
      "extraction_faithfulness_all_ruby" => "unknown"
    }.freeze

    DYNAMIC_CALL_NAMES = %i[
      send __send__ public_send eval instance_eval class_eval module_eval
      define_method define_singleton_method method_missing shared_examples
      shared_examples_for shared_context it_behaves_like include_examples
      include_context prepend extend const_set remove_const alias_method
      module_function
    ].freeze

    SUPPORTED_GROUP_NAMES = %i[describe context].freeze
    SUPPORTED_EXAMPLE_NAMES = %i[it example specify].freeze
    UNSUPPORTED_DSL_NAMES = %i[
      before after around let! subject! pending skip xit xspecify xexample
      xdescribe xcontext fit fdescribe fcontext
    ].freeze

    RSPEC_TIMEOUT_SECONDS = 90
    TRACE_FORMATTER_NAME = "CapRspecTraceFormatter"

    module_function

    def unknown_boundaries
      UNKNOWN_BOUNDARIES.dup
    end

    # Public static extraction entry point. Returns a JSON-friendly hash.
    def extract_source(source, path: "inline_spec.rb")
      parsed = parse_for_extraction(source.to_s, path: path)
      result = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "capability" => CAPABILITY,
        "path" => path,
        "source_sha256" => parsed[:source_sha256],
        "status" => parsed[:status] == :ok ? "extracted" : "unknown",
        "reasons" => parsed[:reasons],
        "specs" => parsed[:specs].map { |spec| public_spec(spec) },
        "explicit_unknown" => unknown_boundaries
      }
      result.merge!(unknown_boundaries)
      result
    end

    def extract_file(spec_path)
      path = File.expand_path(spec_path)
      bytes = File.binread(path)
      source = bytes.dup.force_encoding(Encoding::UTF_8)
      unless source.valid_encoding?
        result = {
          "kind" => KIND,
          "work_id" => WORK_ID,
          "capability" => CAPABILITY,
          "path" => path,
          "source_sha256" => Digest::SHA256.hexdigest(bytes),
          "status" => "unknown",
          "reasons" => ["invalid_utf8_source"],
          "specs" => [],
          "explicit_unknown" => unknown_boundaries
        }
        return result.merge(unknown_boundaries)
      end
      extract_source(source, path: path)
    rescue SystemCallError, IOError => e
      result = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "capability" => CAPABILITY,
        "path" => spec_path.to_s,
        "source_sha256" => nil,
        "status" => "unknown",
        "reasons" => ["read_error:#{e.class}"],
        "specs" => [],
        "explicit_unknown" => unknown_boundaries
      }
      result.merge(unknown_boundaries)
    end

    # Aliases used by command line wrappers and library callers.
    def extract(spec_path)
      extract_file(spec_path)
    end

    # Full pipeline: Prism extraction -> isolated RSpec trace -> strict
    # one-to-one correspondence -> Lean certificate generation/verification.
    def analyze(spec_path, output_dir = nil)
      path = File.expand_path(spec_path.to_s)
      output_dir = File.expand_path(output_dir) if output_dir
      report = base_report(path)

      begin
        bytes = File.binread(path)
      rescue SystemCallError, IOError => e
        return finish_unknown(report, output_dir, ["read_error:#{e.class}"])
      end

      source = bytes.dup.force_encoding(Encoding::UTF_8)
      unless source.valid_encoding?
        report["source_sha256"] = Digest::SHA256.hexdigest(bytes)
        return finish_unknown(report, output_dir, ["invalid_utf8_source"])
      end

      parsed = parse_for_extraction(source, path: path)
      report["source_sha256"] = parsed[:source_sha256]
      report["specs"] = parsed[:specs].map { |spec| public_spec(spec) }
      report["dynamic_constructs"] = parsed[:dynamic_constructs]
      report["unmodeled_matchers"] = parsed[:unmodeled_matchers]
      report["reasons"] = parsed[:reasons].dup

      if parsed[:status] != :ok
        report["correspondence"] = {
          "status" => "unknown",
          "ast_count" => parsed[:specs].length,
          "runtime_count" => 0,
          "strict_one_to_one" => false,
          "reasons" => parsed[:reasons].dup
        }
        return finish_unknown(report, output_dir, parsed[:reasons])
      end

      runtime = run_rspec(path)
      report["runtime"] = runtime
      runtime_events = runtime["events"] || []
      correspondence = check_correspondence(parsed[:specs], runtime_events, runtime)
      report["correspondence"] = correspondence

      unless correspondence["status"] == "verified"
        report["reasons"].concat(correspondence["reasons"])
        report["reasons"].uniq!
        return finish_unknown(report, output_dir, report["reasons"])
      end

      traces = runtime_events.each_with_index.map do |event, index|
        {
          "id" => index,
          "spec_id" => index,
          "verdict" => event["verdict"],
          "description" => event["full_description"],
          "line" => event["line_number"],
          "status" => event["status"]
        }
      end
      report["traces"] = traces

      unless output_dir
        Dir.mktmpdir("cap_rspec_extraction") do |dir|
          return analyze_certificate_into(report, parsed, traces, dir)
        end
      end

      analyze_certificate_into(report, parsed, traces, output_dir)
    rescue StandardError => e
      report ||= base_report(path)
      finish_unknown(report, output_dir, ["internal_error:#{e.class}:#{e.message}"])
    end

    def verify_certificate(certificate_path, expected_sha256: nil)
      path = File.expand_path(certificate_path.to_s)
      return { "status" => "unknown", "reason" => "missing_certificate" } unless File.file?(path)

      bytes = File.binread(path)
      actual = Digest::SHA256.hexdigest(bytes)
      if expected_sha256 && actual != expected_sha256
        return {
          "status" => "unknown",
          "reason" => "certificate_sha256_mismatch",
          "sha256" => actual,
          "expected_sha256" => expected_sha256
        }
      end

      text = bytes.dup.force_encoding(Encoding::UTF_8)
      return { "status" => "unknown", "reason" => "invalid_utf8_certificate" } unless text.valid_encoding?

      result = GenAudit.verify(File.dirname(path), File.basename(path), text)
      result.merge("path" => path)
    rescue StandardError => e
      { "status" => "unknown", "reason" => "verify_error:#{e.class}:#{e.message}", "path" => path }
    end

    def verify_certificate_file(certificate_path, expected_sha256: nil)
      verify_certificate(certificate_path, expected_sha256: expected_sha256)
    end

    # CLI entry point for tools/cap_rspec_extraction.rb.
    # Returns 0 for proved, 1 for unknown/mismatch, 2 for bad arguments.
    def run(argv)
      args = Array(argv)
      if args.length != 2
        warn "usage: cap_rspec_extraction.rb <spec_file> <output_dir>"
        return 2
      end

      spec_path, output_dir = args
      unless File.file?(spec_path)
        warn "spec file not found: #{spec_path}"
        return 2
      end
      if File.exist?(output_dir) && !File.directory?(output_dir)
        warn "output path is not a directory: #{output_dir}"
        return 2
      end

      report = analyze(spec_path, output_dir)
      puts JSON.generate(report)
      if report["status"] == "proved" &&
         report.dig("certificate", "status") == "proved" &&
         report.dig("correspondence", "strict_one_to_one") == true
        0
      else
        1
      end
    rescue SystemCallError, ArgumentError => e
      warn "cap_rspec_extraction: #{e.message}"
      2
    end

    # ------------------------------------------------------------------
    # Static Prism extraction
    # ------------------------------------------------------------------

    def parse_for_extraction(source, path: "inline_spec.rb")
      sha = Digest::SHA256.hexdigest(source)
      reasons = []
      dynamic_names = []
      unmodeled = []
      result = Prism.parse(source)
      unless result.success? && result.errors.empty?
        messages = result.errors.map(&:message).uniq
        return {
          status: :unknown,
          source_sha256: sha,
          reasons: ["parse_error:#{messages.join(';')}"],
          dynamic_constructs: [],
          unmodeled_matchers: [],
          program: [],
          specs: []
        }
      end

      root = result.value
      scan_dynamic_constructs(root, dynamic_names, reasons)
      unless dynamic_names.empty?
        reasons << "dynamic_construct:#{dynamic_names.uniq.join(',')}"
      end

      parser = make_parser(reasons, unmodeled)
      program = parser.call(root, path)
      if !reasons.empty? || program.nil?
        reasons << "extraction_failed" if reasons.empty?
        return {
          status: :unknown,
          source_sha256: sha,
          reasons: reasons.uniq,
          dynamic_constructs: dynamic_names.uniq,
          unmodeled_matchers: unmodeled.uniq,
          program: [],
          specs: []
        }
      end

      specs = []
      eval_issues = []
      extract_nodes_from_program(program, { lets: [], subject: nil }, [], specs, eval_issues)
      unless eval_issues.empty?
        return {
          status: :unknown,
          source_sha256: sha,
          reasons: (reasons + eval_issues).uniq,
          dynamic_constructs: dynamic_names.uniq,
          unmodeled_matchers: unmodeled.uniq,
          program: [],
          specs: []
        }
      end

      if specs.empty?
        return {
          status: :unknown,
          source_sha256: sha,
          reasons: ["no_examples"],
          dynamic_constructs: dynamic_names.uniq,
          unmodeled_matchers: unmodeled.uniq,
          program: [],
          specs: []
        }
      end

      {
        status: :ok,
        source_sha256: sha,
        reasons: [],
        dynamic_constructs: [],
        unmodeled_matchers: [],
        program: program,
        specs: specs
      }
    rescue StandardError => e
      {
        status: :unknown,
        source_sha256: sha || Digest::SHA256.hexdigest(source.to_s),
        reasons: ["parse_exception:#{e.class}:#{e.message}"],
        dynamic_constructs: dynamic_names || [],
        unmodeled_matchers: unmodeled || [],
        program: [],
        specs: []
      }
    end

    def scan_dynamic_constructs(node, dynamic_names, reasons)
      return unless node
      if node.is_a?(Prism::CallNode) && DYNAMIC_CALL_NAMES.include?(node.name)
        dynamic_names << node.name.to_s
        reasons << "dynamic_construct:#{node.name}"
      end
      if node.is_a?(Prism::DefNode) || node.is_a?(Prism::ClassNode) ||
         node.is_a?(Prism::ModuleNode) || node.is_a?(Prism::SingletonClassNode)
        reasons << "unsupported_definition:#{node.class.name.split('::').last}"
      end
      node.compact_child_nodes.each { |child| scan_dynamic_constructs(child, dynamic_names, reasons) }
    end

    def make_parser(reasons, unmodeled)
      lambda do |root, _path|
        statements = root_statements(root)
        nodes = []
        statements.each do |stmt|
          next if ignored_top_level_require?(stmt)
          node = parse_top_statement(stmt, reasons, unmodeled)
          nodes << node if node
        end
        return nil unless reasons.empty?
        nodes
      end
    end

    def root_statements(root)
      return [] unless root.is_a?(Prism::ProgramNode)
      stmts = root.statements
      return [] unless stmts.is_a?(Prism::StatementsNode)
      stmts.body
    end

    def ignored_top_level_require?(node)
      node.is_a?(Prism::CallNode) &&
        %i[require require_relative].include?(node.name) &&
        node.receiver.nil? && node.block.nil?
    end

    def parse_top_statement(node, reasons, unmodeled)
      if node.is_a?(Prism::CallNode) && SUPPORTED_GROUP_NAMES.include?(node.name)
        parse_group(node, reasons, unmodeled)
      else
        reasons << "unsupported_top_level:#{node_label(node)}"
        nil
      end
    end

    def parse_group(node, reasons, unmodeled)
      kind = node.name.to_s
      unless valid_group_receiver?(node.receiver)
        reasons << "unsupported_group_receiver:#{node_label(node.receiver)}"
        return nil
      end
      args = call_arguments(node)
      if args.length != 1
        reasons << "unsupported_group_arity:#{kind}:#{args.length}"
        return nil
      end
      name = literal_name(args.first)
      unless name
        reasons << "unsupported_group_name:#{node_label(args.first)}"
        return nil
      end
      block = node.block
      unless block.is_a?(Prism::BlockNode)
        reasons << "unsupported_group_without_block:#{name}"
        return nil
      end
      body = block_statements(block)
      if body.empty?
        reasons << "empty_group:#{name}"
        return nil
      end
      children = body.filter_map do |child|
        parse_group_child(child, reasons, unmodeled)
      end
      return nil unless reasons.empty?
      { kind: :group, group_kind: kind, name: name, children: children }
    end

    def valid_group_receiver?(receiver)
      return true if receiver.nil?
      return true if receiver.is_a?(Prism::ConstantReadNode) && receiver.name == :RSpec
      receiver.is_a?(Prism::ConstantPathNode) && constant_path_name(receiver) == "RSpec"
    end

    def parse_group_child(node, reasons, unmodeled)
      unless node.is_a?(Prism::CallNode)
        reasons << "unsupported_dsl_statement:#{node_label(node)}"
        return nil
      end
      if UNSUPPORTED_DSL_NAMES.include?(node.name)
        reasons << "unsupported_dsl:#{node.name}"
        return nil
      end
      case node.name
      when :describe, :context
        parse_group(node, reasons, unmodeled)
      when :let
        parse_let(node, reasons)
      when :subject
        parse_subject(node, reasons)
      when *SUPPORTED_EXAMPLE_NAMES
        parse_example(node, reasons, unmodeled)
      else
        reasons << "unsupported_dsl:#{node.name}"
        nil
      end
    end

    def parse_let(node, reasons)
      unless node.receiver.nil?
        reasons << "unsupported_let_receiver"
        return nil
      end
      args = call_arguments(node)
      if args.length != 1
        reasons << "unsupported_let_arity:#{args.length}"
        return nil
      end
      name = literal_name(args.first)
      unless name
        reasons << "unsupported_let_name:#{node_label(args.first)}"
        return nil
      end
      block = node.block
      unless block.is_a?(Prism::BlockNode)
        reasons << "unsupported_let_without_block:#{name}"
        return nil
      end
      expr = single_block_statement(block, reasons, "let:#{name}")
      value = expr && parse_literal_value(expr)
      unless value
        reasons << "unsupported_let_value:#{name}"
        return nil
      end
      { kind: :let, name: name, value: value }
    end

    def parse_subject(node, reasons)
      unless node.receiver.nil?
        reasons << "unsupported_subject_receiver"
        return nil
      end
      args = call_arguments(node)
      if args.length > 1
        reasons << "unsupported_subject_arity:#{args.length}"
        return nil
      end
      if args.length == 1 && literal_name(args.first).nil?
        reasons << "unsupported_subject_name:#{node_label(args.first)}"
        return nil
      end
      block = node.block
      unless block.is_a?(Prism::BlockNode)
        reasons << "unsupported_subject_without_block"
        return nil
      end
      expr = single_block_statement(block, reasons, "subject")
      value = expr && parse_literal_value(expr)
      unless value
        reasons << "unsupported_subject_value"
        return nil
      end
      { kind: :subject, value: value }
    end

    def parse_example(node, reasons, unmodeled)
      unless node.receiver.nil?
        reasons << "unsupported_example_receiver:#{node_label(node.receiver)}"
        return nil
      end
      args = call_arguments(node)
      if args.length > 1
        reasons << "unsupported_example_arity:#{args.length}"
        return nil
      end
      name = args.empty? ? "" : literal_name(args.first)
      unless name
        reasons << "unsupported_example_name:#{node_label(args.first)}"
        return nil
      end
      block = node.block
      unless block.is_a?(Prism::BlockNode)
        reasons << "unsupported_example_without_block:#{name}"
        return nil
      end
      statement = single_block_statement(block, reasons, "example:#{name}")
      return nil unless statement

      unless statement.is_a?(Prism::CallNode) &&
             %i[to not_to to_not].include?(statement.name)
        reasons << "unsupported_expectation_method:#{node_label(statement)}"
        return nil
      end
      expect_node = statement.receiver
      unless expect_node.is_a?(Prism::CallNode) && expect_node.name == :expect &&
             expect_node.receiver.nil?
        reasons << "unsupported_expect_receiver:#{node_label(expect_node)}"
        return nil
      end
      matcher_args = call_arguments(statement)
      if matcher_args.length != 1
        reasons << "unsupported_matcher_arity:#{matcher_args.length}"
        return nil
      end
      matcher = parse_matcher(matcher_args.first, reasons, unmodeled)
      return nil unless matcher

      actual = parse_expect_actual(expect_node, reasons)
      return nil unless actual

      polarity = statement.name == :to ? "to" : "notTo"
      {
        kind: :example,
        name: name,
        expr: actual,
        polarity: polarity,
        matcher: matcher,
        line: node.location.start_line
      }
    end

    def parse_expect_actual(expect_node, reasons)
      args = call_arguments(expect_node)
      has_block = !expect_node.block.nil?
      if args.length == 1 && !has_block
        return parse_actual_expr(args.first, reasons)
      end
      if args.empty? && has_block && expect_node.block.is_a?(Prism::BlockNode)
        return parse_raise_block(expect_node.block, reasons)
      end
      reasons << "unsupported_expect_actual"
      nil
    end

    def parse_actual_expr(node, reasons)
      node = unwrap_parentheses(node)
      value = parse_literal_value(node)
      return { tag: :lit, value: value } if value

      if node.is_a?(Prism::CallNode) && node.receiver.nil? &&
         call_arguments(node).empty? && node.block.nil?
        if node.name == :subject
          return { tag: :subject }
        end
        return { tag: :var, name: node.name.to_s }
      end

      reasons << "unsupported_actual_expr:#{node_label(node)}"
      nil
    end

    def parse_raise_block(block, reasons)
      stmt = single_block_statement(block, reasons, "expect_block")
      unless stmt.is_a?(Prism::CallNode) && stmt.name == :raise && stmt.receiver.nil?
        reasons << "unsupported_expect_block:#{node_label(stmt)}"
        return nil
      end
      args = call_arguments(stmt)
      if args.length > 2
        reasons << "unsupported_raise_arity:#{args.length}"
        return nil
      end
      class_name =
        if args.empty?
          "RuntimeError"
        else
          first = unwrap_parentheses(args.first)
          if first.is_a?(Prism::StringNode)
            "RuntimeError"
          else
            constant_class_name(first)
          end
        end
      unless class_name
        reasons << "unsupported_raise_argument:#{node_label(args.first)}"
        return nil
      end
      { tag: :lit, value: { tag: :raised, name: class_name } }
    end

    def parse_matcher(node, reasons, unmodeled)
      node = unwrap_parentheses(node)
      unless node.is_a?(Prism::CallNode)
        reasons << "unsupported_matcher_expression:#{node_label(node)}"
        return nil
      end

      name = node.name
      args = call_arguments(node)

      case name
      when :eq
        unless node.receiver.nil? && args.length == 1
          reasons << "unsupported_matcher_shape:eq"
          return nil
        end
        expected = parse_literal_value(unwrap_parentheses(args.first))
        unless expected
          reasons << "unsupported_matcher_expected:eq"
          return nil
        end
        { tag: :eq, expected: expected }
      when :be_between
        unless node.receiver.nil? && args.length == 2
          reasons << "unsupported_matcher_shape:be_between"
          return nil
        end
        lo = literal_integer(args[0])
        hi = literal_integer(args[1])
        unless lo && hi
          reasons << "unsupported_matcher_bounds:be_between"
          return nil
        end
        { tag: :be_between, lo: lo, hi: hi, inclusive: true }
      when :inclusive, :exclusive
        inner = parse_matcher(node.receiver, reasons, unmodeled)
        unless inner && inner[:tag] == :be_between && args.empty?
          reasons << "unsupported_matcher_shape:#{name}"
          return nil
        end
        inner.merge(inclusive: name == :inclusive)
      when :include
        unless node.receiver.nil? && args.length == 1
          reasons << "unsupported_matcher_shape:include"
          return nil
        end
        elem = literal_integer(args.first)
        unless elem
          reasons << "unsupported_matcher_expected:include"
          return nil
        end
        { tag: :include_elem, elem: elem }
      when :raise_error
        unless node.receiver.nil? && args.length <= 1
          reasons << "unsupported_matcher_shape:raise_error"
          return nil
        end
        err_name =
          if args.empty?
            ""
          else
            constant_class_name(unwrap_parentheses(args.first))
          end
        unless err_name
          reasons << "unsupported_matcher_expected:raise_error"
          return nil
        end
        { tag: :raise_err, name: err_name }
      when :and, :or
        unless args.length == 1
          reasons << "unsupported_matcher_shape:#{name}"
          return nil
        end
        left = parse_matcher(node.receiver, reasons, unmodeled)
        right = parse_matcher(args.first, reasons, unmodeled)
        unless left && right
          reasons << "unsupported_compound:#{name}"
          return nil
        end
        { tag: name, left: left, right: right }
      else
        unmodeled << name.to_s
        reasons << "unmodeled_matcher:#{name}"
        nil
      end
    end

    def parse_literal_value(node)
      node = unwrap_parentheses(node)
      case node
      when Prism::IntegerNode
        { tag: :int, value: node.value }
      when Prism::TrueNode
        { tag: :bool, value: true }
      when Prism::FalseNode
        { tag: :bool, value: false }
      when Prism::StringNode
        { tag: :str, value: node.unescaped }
      when Prism::NilNode
        { tag: :nil }
      when Prism::ArrayNode
        elements = node.elements
        ints = elements.map { |elem| literal_integer(elem) }
        return nil if ints.any?(&:nil?)
        { tag: :list_int, value: ints }
      when Prism::CallNode
        if node.receiver.nil? && call_arguments(node).empty? && node.block.nil? &&
           node.name == :-@
          nil
        end
      else
        nil
      end
    end

    def literal_integer(node)
      node = unwrap_parentheses(node)
      return node.value if node.is_a?(Prism::IntegerNode)
      nil
    end

    def unwrap_parentheses(node)
      while node.is_a?(Prism::ParenthesesNode)
        body = node.body
        if body.is_a?(Prism::StatementsNode) && body.body.length == 1
          node = body.body.first
        else
          return node
        end
      end
      node
    end

    def literal_name(node)
      node = unwrap_parentheses(node)
      case node
      when Prism::StringNode
        node.unescaped
      when Prism::SymbolNode
        node.unescaped
      when Prism::ConstantReadNode
        node.name.to_s
      when Prism::ConstantPathNode
        constant_path_name(node)
      else
        nil
      end
    end

    def constant_class_name(node)
      node = unwrap_parentheses(node)
      case node
      when Prism::ConstantReadNode
        node.name.to_s
      when Prism::ConstantPathNode
        constant_path_name(node)
      else
        nil
      end
    end

    def constant_path_name(node)
      if node.respond_to?(:full_name) && node.method(:full_name).arity == 0
        node.full_name
      else
        node.slice.sub(/\A::/, "")
      end
    rescue StandardError
      node.slice.sub(/\A::/, "")
    end

    def block_statements(block)
      body = block&.body
      return [] unless body.is_a?(Prism::StatementsNode)
      body.body
    end

    def single_block_statement(block, reasons, context)
      statements = block_statements(block)
      if statements.length != 1
        reasons << "unsupported_block_shape:#{context}:#{statements.length}"
        return nil
      end
      statements.first
    end

    def call_arguments(node)
      return [] unless node.respond_to?(:arguments) && node.arguments
      args = node.arguments.arguments
      args.is_a?(Array) ? args : []
    end

    def node_label(node)
      return "nil" if node.nil?
      if node.respond_to?(:name) && node.name
        "#{node.class.name.split('::').last}:#{node.name}"
      else
        node.class.name.split("::").last
      end
    rescue StandardError
      "unknown"
    end

    def extract_nodes_from_program(nodes, env, scope, specs, issues)
      nodes.each { |node| extract_node_from_program(node, env, scope, specs, issues) }
    end

    def extract_node_from_program(node, env, scope, specs, issues)
      case node[:kind]
      when :group
        child_env = apply_decls(env, node[:children])
        extract_nodes_from_program(node[:children], child_env, scope + [node[:name]], specs, issues)
      when :let, :subject
        nil
      when :example
        actual = eval_expr(env, node[:expr])
        if actual.nil?
          issues << "unresolved_actual:#{node[:name]}:#{expr_label(node[:expr])}"
          return
        end
        specs << {
          id: specs.length,
          scope: scope.dup,
          example_name: node[:name],
          actual: actual,
          polarity: node[:polarity],
          matcher: node[:matcher],
          line: node[:line]
        }
      end
    end

    def apply_decls(env, children)
      out = { lets: env[:lets].dup, subject: env[:subject] }
      children.each do |child|
        case child[:kind]
        when :let
          out[:lets].unshift([child[:name], child[:value]])
        when :subject
          out[:subject] = child[:value]
        end
      end
      out
    end

    def eval_expr(env, expr)
      case expr[:tag]
      when :lit
        expr[:value]
      when :var
        pair = env[:lets].find { |name, _value| name == expr[:name] }
        pair ? pair[1] : nil
      when :subject
        env[:subject]
      else
        nil
      end
    end

    def expr_label(expr)
      return "subject" if expr[:tag] == :subject
      return expr[:name].to_s if expr[:tag] == :var
      expr[:tag].to_s
    end

    # ------------------------------------------------------------------
    # Value / matcher semantics mirroring Rails/CapRspecExtraction.lean
    # ------------------------------------------------------------------

    def matcher_holds?(matcher, actual)
      case matcher[:tag]
      when :eq
        value_equal?(matcher[:expected], actual)
      when :be_between
        return false unless actual[:tag] == :int
        n = actual[:value]
        if matcher[:inclusive]
          matcher[:lo] <= n && n <= matcher[:hi]
        else
          matcher[:lo] < n && n < matcher[:hi]
        end
      when :include_elem
        actual[:tag] == :list_int && actual[:value].include?(matcher[:elem])
      when :raise_err
        return false unless actual[:tag] == :raised
        matcher[:name] == "" || matcher[:name] == actual[:name]
      when :and
        matcher_holds?(matcher[:left], actual) && matcher_holds?(matcher[:right], actual)
      when :or
        matcher_holds?(matcher[:left], actual) || matcher_holds?(matcher[:right], actual)
      else
        false
      end
    end

    def value_equal?(left, right)
      return false unless left[:tag] == right[:tag]
      case left[:tag]
      when :int, :bool, :str, :raised
        left[:value] == right[:value]
      when :list_int
        left[:value] == right[:value]
      when :nil
        true
      else
        false
      end
    end

    def spec_verdict(spec)
      holds = matcher_holds?(spec[:matcher], spec[:actual])
      spec[:polarity] == "to" ? holds : !holds
    end

    def public_spec(spec)
      {
        "id" => spec[:id],
        "scope" => spec[:scope],
        "example_name" => spec[:example_name],
        "exampleName" => spec[:example_name],
        "actual" => value_to_json(spec[:actual]),
        "polarity" => spec[:polarity] == "notTo" ? "not_to" : spec[:polarity],
        "lean_polarity" => spec[:polarity],
        "matcher" => matcher_to_json(spec[:matcher]),
        "spec_verdict" => spec_verdict(spec),
        "line" => spec[:line]
      }
    end

    def value_to_json(value)
      case value[:tag]
      when :int
        { "kind" => "int", "value" => value[:value] }
      when :bool
        { "kind" => "bool", "value" => value[:value] }
      when :str
        { "kind" => "str", "value" => value[:value] }
      when :list_int
        { "kind" => "list_int", "value" => value[:value] }
      when :raised
        { "kind" => "raised", "value" => value[:name] }
      when :nil
        { "kind" => "nil" }
      else
        { "kind" => value[:tag].to_s }
      end
    end

    def matcher_to_json(matcher)
      case matcher[:tag]
      when :eq
        { "kind" => "eq", "expected" => value_to_json(matcher[:expected]) }
      when :be_between
        {
          "kind" => "be_between",
          "lo" => matcher[:lo],
          "hi" => matcher[:hi],
          "inclusive" => matcher[:inclusive]
        }
      when :include_elem
        { "kind" => "include", "elem" => matcher[:elem] }
      when :raise_err
        { "kind" => "raise_error", "error_name" => matcher[:name] }
      when :and, :or
        {
          "kind" => matcher[:tag].to_s,
          "left" => matcher_to_json(matcher[:left]),
          "right" => matcher_to_json(matcher[:right])
        }
      else
        { "kind" => matcher[:tag].to_s }
      end
    end

    # ------------------------------------------------------------------
    # Isolated live RSpec trace formatter execution
    # ------------------------------------------------------------------

    def run_rspec(spec_path)
      Dir.mktmpdir("cap-rspec-trace") do |dir|
        trace_path = File.join(dir, "trace.jsonl")
        formatter_path = File.join(dir, "cap_rspec_trace_formatter.rb")
        options_path = File.join(dir, "empty_rspec_options")
        File.write(options_path, "", encoding: "UTF-8")
        File.write(formatter_path, trace_formatter_source, encoding: "UTF-8")

        env = {
          "CAP_RSPEC_TRACE_OUT" => trace_path,
          "SPEC_OPTS" => nil,
          "RUBYOPT" => nil,
          "RUBYLIB" => nil,
          "BUNDLE_GEMFILE" => nil,
          "RSPEC_CONFIG_PATH" => nil
        }
        command = [
          RbConfig.ruby,
          "-I", File.dirname(spec_path),
          "-S", "rspec",
          "--options", options_path,
          "--order", "defined",
          "--require", formatter_path,
          "--format", TRACE_FORMATTER_NAME,
          spec_path
        ]

        stdout, stderr, status, timed_out = capture_subprocess(env, command, dir)
        raw_events = []
        if File.file?(trace_path)
          File.readlines(trace_path, encoding: "UTF-8").each do |line|
            next if line.strip.empty?
            raw_events << JSON.parse(line)
          rescue JSON::ParserError
            nil
          end
        end

        terminal = raw_events.select do |event|
          %w[example_passed example_failed example_pending example_skipped].include?(event["kind"])
        end
        events = terminal.each_with_index.map do |event, index|
          status_name = event["status"].to_s
          verdict =
            case status_name
            when "passed" then true
            when "failed" then false
            else nil
            end
          {
            "index" => index,
            "id" => event["example_id"],
            "description" => event["description"],
            "full_description" => event["full_description"],
            "line_number" => event["line_number"],
            "status" => status_name,
            "verdict" => verdict,
            "exception_class" => event["exception_class"],
            "exception_message" => event["exception_message"]
          }
        end
        summary = raw_events.reverse.find { |event| event["kind"] == "suite_finished" } || {}
        exit_code = status ? status.exitstatus : nil
        {
          "status" => (!timed_out && exit_code == 0 && events.none? { |e| e["verdict"].nil? }) ? "completed" : "unknown",
          "exit_code" => exit_code,
          "timed_out" => timed_out,
          "clean_subprocess" => true,
          "formatter" => TRACE_FORMATTER_NAME,
          "rspec_core_version" => summary["rspec_core_version"],
          "rspec_expectations_version" => summary["rspec_expectations_version"],
          "events" => events,
          "stdout" => stdout.to_s[0, 4000],
          "stderr" => stderr.to_s[0, 4000]
        }
      end
    rescue StandardError => e
      {
        "status" => "unknown",
        "exit_code" => nil,
        "timed_out" => false,
        "clean_subprocess" => true,
        "formatter" => TRACE_FORMATTER_NAME,
        "rspec_core_version" => nil,
        "rspec_expectations_version" => nil,
        "events" => [],
        "stdout" => "",
        "stderr" => "runtime_error:#{e.class}:#{e.message}"
      }
    end

    def capture_subprocess(env, command, chdir)
      stdin, stdout, stderr, wait_thread = Open3.popen3(env, *command, chdir: chdir)
      stdin.close
      stdout_thread = Thread.new { stdout.read rescue "" }
      stderr_thread = Thread.new { stderr.read rescue "" }
      timed_out = false
      begin
        Timeout.timeout(RSPEC_TIMEOUT_SECONDS) { wait_thread.join }
      rescue Timeout::Error
        timed_out = true
        begin
          Process.kill("KILL", wait_thread.pid)
        rescue Errno::ESRCH, Errno::EINVAL
          nil
        end
        wait_thread.join(2)
      end
      [stdout_thread.value, stderr_thread.value, wait_thread.value, timed_out]
    rescue SystemCallError => e
      [nil, e.message, nil, false]
    end

    def trace_formatter_source
      <<~'RUBY'
        # frozen_string_literal: true
        require "json"

        class CapRspecTraceFormatter
          RSpec::Core::Formatters.register self,
            :example_started, :example_passed, :example_failed,
            :example_pending, :example_skipped, :close

          def initialize(_output)
            @path = ENV.fetch("CAP_RSPEC_TRACE_OUT")
            @file = File.open(@path, "w")
            @seq = 0
            @closed = false
          end

          def example_started(notification)
            example = notification.example
            record(
              "kind" => "example_started",
              "example_id" => example.id,
              "description" => example.description,
              "full_description" => example.full_description,
              "file_path" => example.metadata[:file_path].to_s,
              "line_number" => example.metadata[:line_number]
            )
          end

          def example_passed(notification)
            terminal("example_passed", notification, "passed")
          end

          def example_failed(notification)
            terminal("example_failed", notification, "failed")
          end

          def example_pending(notification)
            terminal("example_pending", notification, "pending")
          end

          def example_skipped(notification)
            terminal("example_skipped", notification, "skipped")
          end

          def close(_notification)
            return if @closed
            @closed = true
            record(
              "kind" => "suite_finished",
              "rspec_core_version" => defined?(RSpec::Core::Version::STRING) ? RSpec::Core::Version::STRING : nil,
              "rspec_expectations_version" => defined?(RSpec::Expectations::Version::STRING) ? RSpec::Expectations::Version::STRING : nil
            )
            @file.flush
            @file.close unless @file.closed?
          end

          private

          def terminal(kind, notification, status)
            example = notification.example
            exception = example.execution_result.exception
            record(
              "kind" => kind,
              "example_id" => example.id,
              "description" => example.description,
              "full_description" => example.full_description,
              "file_path" => example.metadata[:file_path].to_s,
              "line_number" => example.metadata[:line_number],
              "status" => status,
              "exception_class" => exception ? exception.class.name : nil,
              "exception_message" => exception ? exception.message.to_s[0, 500] : nil
            )
          end

          def record(payload)
            @seq += 1
            @file.puts(JSON.generate(payload.merge("seq" => @seq)))
            @file.flush
          end
        end
      RUBY
    end

    # ------------------------------------------------------------------
    # Strict one-to-one AST-to-runtime trace verification
    # ------------------------------------------------------------------

    def check_correspondence(specs, events, runtime)
      reasons = []
      unless runtime["timed_out"] != true
        reasons << "rspec_timeout"
      end
      unless runtime["exit_code"] == 0
        reasons << "rspec_exit_nonzero:#{runtime['exit_code']}"
      end
      core = runtime["rspec_core_version"].to_s
      expectations = runtime["rspec_expectations_version"].to_s
      unless core.start_with?("3.13.") && expectations.start_with?("3.13.")
        reasons << "unexpected_rspec_version:core=#{core}:expectations=#{expectations}"
      end
      if specs.length != events.length
        reasons << "trace_count_mismatch:ast=#{specs.length}:runtime=#{events.length}"
      end

      if specs.length == events.length
        specs.each_with_index do |spec, index|
          event = events[index]
          expected_full = (spec[:scope] + [spec[:example_name]]).join(" ")
          if event["full_description"].to_s != expected_full
            reasons << "description_mismatch:#{index}:#{event['full_description']}!=#{expected_full}"
          end
          if event["description"].to_s != spec[:example_name].to_s
            reasons << "example_name_mismatch:#{index}:#{event['description']}!=#{spec[:example_name]}"
          end
          if !event["line_number"].nil? && !spec[:line].nil? && event["line_number"] != spec[:line]
            reasons << "line_mismatch:#{index}:#{event['line_number']}!=#{spec[:line]}"
          end
          expected_verdict = spec_verdict(spec)
          if event["verdict"].nil?
            reasons << "runtime_status_unsupported:#{index}:#{event['status']}"
          elsif event["verdict"] != expected_verdict
            reasons << "verdict_mismatch:#{index}:ast=#{expected_verdict}:runtime=#{event['verdict']}"
          end
        end
      end

      status =
        if reasons.empty?
          "verified"
        else
          "unknown"
        end
      {
        "status" => status,
        "strict_one_to_one" => reasons.empty?,
        "ast_count" => specs.length,
        "runtime_count" => events.length,
        "reasons" => reasons
      }
    end

    # ------------------------------------------------------------------
    # Lean certificate generation / verification
    # ------------------------------------------------------------------

    def analyze_certificate_into(report, parsed, traces, output_dir)
      FileUtils.mkdir_p(output_dir)
      certificate_text = build_certificate(parsed, traces)
      certificate = GenAudit.verify(output_dir, "certificate.lean", certificate_text)
      report["certificate"] = certificate
      if certificate["status"] == "proved" &&
         report.dig("correspondence", "status") == "verified"
        report["status"] = "proved"
        report["reasons"] = []
      else
        report["status"] = "unknown"
        report["reasons"] << "certificate_#{certificate['status']}" unless certificate["status"] == "proved"
        report["reasons"].uniq!
      end
      write_report(output_dir, report)
      report
    end

    def build_certificate(parsed, traces)
      specs = parsed[:specs]
      program = parsed[:program]
      base = GenAudit.base("CapRspecExtraction")

      nodes = program.map { |node| lean_spec_node(node) }.join(",\n    ")
      spec_items = specs.map { |spec| lean_extracted_spec(spec) }.join(",\n    ")
      trace_items = traces.map { |tr| lean_trace_event(tr) }.join(",\n    ")
      claim_items = traces.each_with_index.map do |_tr, index|
        "{ specId := #{index}, traceId := #{index} }"
      end.join(",\n    ")

      <<~LEAN
        #{base}

        open CapRspecExtraction

        def certificateProgram : SpecProgram :=
          { root := [
              #{nodes}
            ],
            monkeypatch := false,
            openWorld := false }

        def certificateSpecs : List ExtractedSpec := [
            #{spec_items}
          ]

        def certificateTraces : List TraceEvent := [
            #{trace_items}
          ]

        def certificateClaims : List Claim := [
            #{claim_items}
          ]

        theorem certificateExtraction :
            extractSpecs certificateProgram = some certificateSpecs := by
          decide

        theorem certificateBinding :
            bindTraces certificateSpecs certificateTraces = some certificateClaims := by
          decide

        theorem certificateUniqueClaim :
            ClaimsUnique certificateClaims :=
          (trace_1to1_bijection_unique_claim certificateSpecs certificateTraces
            certificateClaims certificateBinding).2.2.1
      LEAN
    end

    def lean_int(value)
      value.negative? ? "(#{value})" : value.to_s
    end

    def lean_string(value)
      s = value.to_s
      escaped = s.each_char.map do |ch|
        case ch
        when "\\" then "\\\\"
        when "\"" then "\\\""
        when "\n" then "\\n"
        when "\r" then "\\r"
        when "\t" then "\\t"
        else ch
        end
      end.join
      "\"#{escaped}\""
    end

    def lean_value(value)
      case value[:tag]
      when :int
        "(.int #{lean_int(value[:value])})"
      when :bool
        "(.bool #{value[:value] ? 'true' : 'false'})"
      when :str
        "(.str #{lean_string(value[:value])})"
      when :list_int
        items = value[:value].map { |n| lean_int(n) }.join(", ")
        "(.listInt [#{items}])"
      when :raised
        "(.raised #{lean_string(value[:name])})"
      when :nil
        ".nil"
      else
        ".nil"
      end
    end

    def lean_expr(expr)
      case expr[:tag]
      when :lit
        "(.lit #{lean_value(expr[:value])})"
      when :var
        "(.var #{lean_string(expr[:name])})"
      when :subject
        ".subjectRef"
      else
        ".subjectRef"
      end
    end

    def lean_polarity(polarity)
      polarity == "notTo" ? ".notTo" : ".to"
    end

    def lean_matcher(matcher)
      case matcher[:tag]
      when :eq
        "(.eq #{lean_value(matcher[:expected])})"
      when :be_between
        "(.beBetween #{lean_int(matcher[:lo])} #{lean_int(matcher[:hi])} #{matcher[:inclusive] ? 'true' : 'false'})"
      when :include_elem
        "(.includeElem #{lean_int(matcher[:elem])})"
      when :raise_err
        "(.raiseErr #{lean_string(matcher[:name])})"
      when :and
        "(.and #{lean_matcher(matcher[:left])} #{lean_matcher(matcher[:right])})"
      when :or
        "(.or #{lean_matcher(matcher[:left])} #{lean_matcher(matcher[:right])})"
      else
        "(.unsupported #{lean_string(matcher[:tag].to_s)})"
      end
    end

    def lean_spec_node(node)
      case node[:kind]
      when :group
        kind = node[:group_kind] == "context" ? ".context" : ".describe"
        children = node[:children].map { |child| lean_spec_node(child) }.join(", ")
        "(.group #{kind} #{lean_string(node[:name])} [#{children}])"
      when :let
        "(.letDecl #{lean_string(node[:name])} #{lean_value(node[:value])})"
      when :subject
        "(.subjectDecl #{lean_value(node[:value])})"
      when :example
        "(.itExample #{lean_string(node[:name])} #{lean_expr(node[:expr])} " \
          "#{lean_polarity(node[:polarity])} #{lean_matcher(node[:matcher])})"
      else
        "(.dynamic .customMatcher)"
      end
    end

    def lean_extracted_spec(spec)
      scope = spec[:scope].map { |name| lean_string(name) }.join(", ")
      "{ id := #{spec[:id]}, scope := [#{scope}], " \
        "exampleName := #{lean_string(spec[:example_name])}, " \
        "actual := #{lean_value(spec[:actual])}, " \
        "polarity := #{lean_polarity(spec[:polarity])}, " \
        "matcher := #{lean_matcher(spec[:matcher])} }"
    end

    def lean_trace_event(trace)
      verdict = trace["verdict"] ? "true" : "false"
      "{ id := #{trace['id']}, specId := #{trace['spec_id']}, verdict := #{verdict} }"
    end

    # ------------------------------------------------------------------
    # Report helpers
    # ------------------------------------------------------------------

    def base_report(path)
      report = {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "capability" => CAPABILITY,
        "status" => "unknown",
        "spec_path" => path,
        "source_sha256" => nil,
        "specs" => [],
        "dynamic_constructs" => [],
        "unmodeled_matchers" => [],
        "reasons" => [],
        "runtime" => nil,
        "correspondence" => {
          "status" => "unknown",
          "strict_one_to_one" => false,
          "ast_count" => 0,
          "runtime_count" => 0,
          "reasons" => []
        },
        "certificate" => {
          "status" => "unknown",
          "reason" => "not_generated"
        },
        "explicit_unknown" => unknown_boundaries
      }
      report.merge(unknown_boundaries)
    end

    def finish_unknown(report, output_dir, reasons)
      report["status"] = "unknown"
      report["reasons"] = Array(reasons).uniq
      report["correspondence"] ||= {
        "status" => "unknown",
        "strict_one_to_one" => false,
        "ast_count" => 0,
        "runtime_count" => 0,
        "reasons" => report["reasons"].dup
      }
      report["certificate"] ||= { "status" => "unknown", "reason" => "not_generated" }
      if output_dir
        begin
          FileUtils.mkdir_p(output_dir)
          write_report(output_dir, report)
        rescue StandardError
          nil
        end
      end
      report
    end

    def write_report(output_dir, report)
      File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
    end
  end
end
