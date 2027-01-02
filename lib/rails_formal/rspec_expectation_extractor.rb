# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "timeout"
require "time"
require "tmpdir"

module RailsFormal
  # Work 1 (#200 W-RF03.1): RSpec Expectation Extractor & Isolated Runtime Reconciler.
  #
  # Scope (PR 1): Neutral integer amount predicate with literal inputs and value
  # equality / negation (`eq`, `be`, `eql` with `.to` / `.not_to`).
  #
  # Strictly separates:
  #   - Static expectation requirements (`expected_value`) from runtime observations (`observed_value`)
  #   - Execution statuses (`passed`, `failed`, `pending`, `skipped`, `not_executed`, `zero_examples`)
  #   - Extraction statuses (`extracted`, `unsupported_matcher`, `unsupported_input`, `ambiguous_correspondence`, `unresolved`)
  #
  # Never overwrites `expected_value` with `observed_value` on test failure.
  module RSpecExpectationExtractor
    SCHEMA_VERSION = 1
    KIND = "rails_formal_rspec_expectation_ir"
    ISSUE_ID = 200
    WORK_ID = "W-RF03.1"

    ORDER_OPERATORS = %w[< <= > >=].freeze
    MINITEST_COMPARISONS = (ORDER_OPERATORS + %w[== !=]).freeze
    MINITEST_PREDICATE_OPERATORS = %w[empty? zero? positive? negative? even? odd? nil? frozen?].freeze
    MINITEST_ASSERTION_NAMES = %i[assert refute flunk assert_equal refute_equal assert_same refute_same assert_operator refute_operator assert_nil refute_nil assert_raises assert_throws assert_eq assert_true assert_includes refute_includes assert_kind_of refute_kind_of assert_instance_of refute_instance_of assert_empty refute_empty assert_match refute_match assert_in_delta refute_in_delta assert_in_epsilon refute_in_epsilon assert_predicate refute_predicate assert_respond_to refute_respond_to assert_output assert_silent assert_path_exists refute_path_exists assert_pattern refute_pattern].freeze
    DEFAULT_RUNTIME_TIMEOUT_SECONDS = 120.0
    SUPPORTED_VALUE_MATCHERS = %i[eq be eql be_a be_an be_kind_of be_instance_of be_a_kind_of be_an_instance_of a_kind_of an_instance_of].freeze
    CLASS_MATCHERS = %w[be_a be_an be_kind_of be_instance_of be_a_kind_of be_an_instance_of a_kind_of an_instance_of assert_kind_of refute_kind_of assert_instance_of refute_instance_of].freeze
    PREFIX_MATCHERS = %w[start_with end_with].freeze
    EMPTY_MATCHERS = %w[be_empty assert_empty refute_empty].freeze
    MATCH_MATCHERS = %w[match assert_match refute_match].freeze
    COLLECTION_MATCHERS = %w[contain_exactly match_array containing_exactly a_collection_containing_exactly].freeze
    INCLUDE_MATCHERS = %w[include a_collection_including a_hash_including a_string_including].freeze
    EXAMPLE_CALL_NAMES = %i[it specify example].freeze
    SKIPPED_EXAMPLE_CALL_NAMES = %i[xit xspecify xexample].freeze
    MOCK_CALL_NAMES = %i[allow receive double instance_double class_double spy expect_any_instance_of allow_any_instance_of].freeze
    RSPEC_EXTENDED_MOCK_CALL_NAMES = (MOCK_CALL_NAMES + %i[stub stub_everything]).uniq.freeze
    MINITEST_MOCK_CALL_NAMES = %i[stub stub_everything mock].freeze
    NON_SETUP_CALL_NAMES = (
      %i[expect to not_to to_not pending skip aggregate_failures] +
      MINITEST_ASSERTION_NAMES + MOCK_CALL_NAMES + MINITEST_MOCK_CALL_NAMES
    ).uniq.freeze

    module_function

    def capture_runtime(env, *command, chdir:, stdin_data: nil)
      timeout_seconds = begin
        Float(ENV.fetch("RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS", DEFAULT_RUNTIME_TIMEOUT_SECONDS.to_s))
      rescue ArgumentError, TypeError
        DEFAULT_RUNTIME_TIMEOUT_SECONDS
      end
      timeout_seconds = DEFAULT_RUNTIME_TIMEOUT_SECONDS unless timeout_seconds.positive? && timeout_seconds.finite?
      process_group = !Gem.win_platform? && !RbConfig::CONFIG.fetch("host_os", "").match?(/mswin|mingw/i)
      open_options = { chdir: chdir }
      open_options[:pgroup] = true if process_group
      Open3.popen3(env, *command, **open_options) do |stdin, stdout, stderr, wait_thread|
        stdin.write(stdin_data) unless stdin_data.nil?
        stdin.close
        stdout_reader = Thread.new { stdout.read rescue "" }
        stderr_reader = Thread.new { stderr.read rescue "" }
        timed_out = false
        begin
          Timeout.timeout(timeout_seconds) { wait_thread.join }
        rescue Timeout::Error
          timed_out = true
          terminate_runtime_process_group(wait_thread, process_group: process_group)
          # A descendant can outlive the direct child while still holding an
          # inherited pipe open. Closing our read ends here makes timeout a
          # hard boundary instead of waiting forever on the drain threads.
          [stdout, stderr].each { |stream| stream.close unless stream.closed? }
        end
        stdout_text = stdout_reader.value
        stderr_text = stderr_reader.value
        [stdout_text, stderr_text, wait_thread.value, timed_out]
      end
    end

    def terminate_runtime_process_group(wait_thread, process_group:)
      if !process_group && (Gem.win_platform? || RbConfig::CONFIG.fetch("host_os", "").match?(/mswin|mingw/i))
        pid = wait_thread.pid
        system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        begin
          Process.kill("KILL", pid) unless wait_thread.join(1)
        rescue Errno::ESRCH, Errno::EINVAL
          nil
        end
        wait_thread.join
        return
      end

      target = process_group ? -wait_thread.pid : wait_thread.pid
      begin
        Process.kill(process_group ? "TERM" : "KILL", target)
      rescue Errno::ESRCH
        nil
      end
      return if wait_thread.join(0.5)

      begin
        Process.kill("KILL", target)
      rescue Errno::ESRCH
        nil
      end
      wait_thread.join
    end

    # Keep unimplemented Minitest assertion calls visible as unsupported
    # candidates instead of silently treating them as ordinary setup code.
    def minitest_assertion_name?(name)
      MINITEST_ASSERTION_NAMES.include?(name) || name.to_s.match?(/\A(?:assert|refute)_[a-zA-Z0-9_!?]+\z/)
    end

    def minitest_spec_expectation_call?(node)
      node.is_a?(Prism::CallNode) && (node.name.to_s.match?(/\A(?:must|wont)_/) || %i[path_must_exist path_wont_exist].include?(node.name)) &&
        node.receiver.is_a?(Prism::CallNode) && %i[_ value expect].include?(node.receiver.name) &&
        (node.receiver.arguments&.arguments&.one? || node.receiver.block.is_a?(Prism::BlockNode))
    end

    def mock_call_record(node, kind = node.name.to_s)
      {
        "kind" => kind,
        "line" => node.location.start_line,
        "excerpt" => node.location.slice.lines.first.to_s.strip[0, 120]
      }
    end

    def mock_dependency_precondition(kind, line)
      "mock_dependency:#{kind}@L#{line}"
    end

    def setup_statement_record(node, kind: "local_setup")
      {
        "kind" => kind,
        "line" => node.location.start_line,
        "excerpt" => node.location.slice.lines.first.to_s.strip[0, 120]
      }
    end

    def call_named_present?(node, names)
      found = false
      visitor = Class.new(Prism::Visitor) do
        define_method(:visit_call_node) do |n|
          found = true if names.include?(n.name)
          super(n)
        end
      end.new
      node.accept(visitor)
      found
    end

    def node_contains_expect_or_assertion?(node)
      found = false
      visitor = Class.new(Prism::Visitor) do
        define_method(:visit_call_node) do |n|
          if (%i[to not_to to_not].include?(n.name) &&
              n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :expect) ||
             RSpecExpectationExtractor.minitest_assertion_name?(n.name)
            found = true
          end
          super(n)
        end
      end.new
      node.accept(visitor)
      found
    end

    def scenario_prefix_entries(block_node, before_line)
      body = case block_node
             when Prism::BlockNode, Prism::DefNode then block_node.body
             when Prism::ProgramNode then block_node.statements
             else block_node
             end
      return [] unless body.is_a?(Prism::StatementsNode)

      body.body.filter_map do |stmt|
        next if stmt.location.start_line >= before_line
        next if stmt.is_a?(Prism::DefNode) || stmt.is_a?(Prism::ClassNode) || stmt.is_a?(Prism::ModuleNode)
        next if node_contains_expect_or_assertion?(stmt)
        next if call_named_present?(stmt, %i[pending skip])

        setup_statement_record(stmt, kind: "scenario_step")
      end
    end

    # Extract leading non-assertion statements (e.g. local variable setup) from
    # an example/test body. Unknown or unsupported constructs are never guessed:
    # only literal AST slices/locations are recorded, and empty means no setup
    # statement was observed in the leading position.
    def local_setup_entries(block_node)
      body = block_node&.body
      return [] unless body.is_a?(Prism::StatementsNode)

      entries = []
      body.body.each do |stmt|
        break if node_contains_expect_or_assertion?(stmt)
        break if call_named_present?(stmt, %i[pending skip])

        next if call_named_present?(stmt, NON_SETUP_CALL_NAMES)

        entries << setup_statement_record(stmt)
      end
      entries
    end

    def current_revision(repo_root)
      out, _e, st = Open3.capture3("git", "rev-parse", "HEAD", chdir: repo_root)
      st.success? ? out.strip : "unknown"
    rescue StandardError
      "unknown"
    end

    def source_digest_after_observation(path, expected_digest)
      actual_digest = Digest::SHA256.file(path).hexdigest
      [actual_digest == expected_digest, actual_digest]
    rescue Errno::ENOENT, Errno::EACCES
      [false, nil]
    end

    def invalidate_changed_source_observations!(expectations)
      expectations.each do |expectation|
        expectation["execution_status"] = "unknown"
        expectation["runtime_match_status"] = "unknown"
        expectation["observation_status"] = "unknown"
        expectation["runtime_evidence"] = []
        expectation["observed_value"] = nil
        expectation["hypothesis_only"] = true
        expectation["unsupported_reason"] = "source changed during runtime observation; runtime evidence is not bound to the extracted source"
      end
    end

    def extract_literal(node)
      case node
      when Prism::IntegerNode
        [true, node.value]
      when Prism::FloatNode
        [true, node.value]
      when Prism::TrueNode
        [true, true]
      when Prism::FalseNode
        [true, false]
      when Prism::NilNode
        [true, nil]
      when Prism::StringNode
        [true, node.unescaped]
      when Prism::SymbolNode
        [true, symbol_literal(node.unescaped)]
      when Prism::CallNode
        if node.name == :-@ && (node.receiver.is_a?(Prism::IntegerNode) || node.receiver.is_a?(Prism::FloatNode)) &&
           node.arguments.nil? && node.block.nil?
          [true, -node.receiver.value]
        else
          return [false, node.location.slice] unless node.receiver && !node.block && node.arguments&.arguments&.one? && %i[+ - * **].include?(node.name)

          left_ok, left = extract_literal(node.receiver)
          right_ok, right = extract_literal(node.arguments.arguments.first)
          return [false, node.location.slice] unless left_ok && right_ok && left.is_a?(Integer) && right.is_a?(Integer)

          value = case node.name
                  when :+ then left + right
                  when :- then left - right
                  when :* then left * right
                  when :**
                    return [false, node.location.slice] unless right.between?(0, 1024)

                    left**right
                  else
                    return [false, node.location.slice]
                  end
          value.bit_length <= 4096 ? [true, value] : [false, node.location.slice]
        end
      when Prism::ArrayNode
        parsed = node.elements.map { |element| extract_include_literal(element) }
        parsed.all?(&:first) ? [true, parsed.map(&:last)] : [false, node.location.slice]
      when Prism::HashNode
        pairs = node.elements.map do |element|
          return [false, node.location.slice] unless element.is_a?(Prism::AssocNode)

          key_ok, key = extract_literal(element.key)
          value_ok, value = extract_literal(element.value)
          return [false, node.location.slice] unless key_ok && value_ok

          [key, value]
        end
        [true, pairs.to_h]
      else
        [false, node ? node.location.slice : nil]
      end
    end

    def extract_class_name(node)
      return [true, node.name.to_s] if node.is_a?(Prism::ConstantReadNode)
      return [true, node.location.slice] if node.is_a?(Prism::ConstantPathNode)

      [false, node ? node.location.slice : nil]
    end

    def extract_regexp(node)
      return [true, node.location.slice] if node.is_a?(Prism::RegularExpressionNode)

      [false, node ? node.location.slice : nil]
    end

    def extract_match_expected(node)
      ok, value = extract_regexp(node)
      return [ok, value] if ok

      extract_literal(node).then { |lit_ok, lit| lit_ok && lit.is_a?(String) ? [true, lit] : [false, node ? node.location.slice : nil] }
    end

    def extract_prefix_expected(node)
      ok, value = extract_literal(node)
      return [ok, value] if ok && (value.is_a?(String) || value.is_a?(Array) || value.is_a?(Integer) ||
                                  value.is_a?(Float) || value == true || value == false || value.nil? ||
                                  (value.is_a?(Hash) && value["type"] == "symbol"))

      extract_regexp(node)
    end

    def extract_prefix_expected_args(args)
      return [false, nil] unless args.is_a?(Array) && !args.empty?
      return extract_prefix_expected(args.first) if args.one?

      values = args.map { |argument| extract_literal(argument) }
      return [false, nil] unless values.all?(&:first)

      [true, values.map(&:last)]
    end

    def compiled_expected_regexp(expected)
      return nil unless expected.is_a?(String) && expected.start_with?("/")

      parsed = Prism.parse(expected)
      node = parsed.value&.statements&.body&.first
      return nil unless parsed.errors.empty? && node.is_a?(Prism::RegularExpressionNode)

      Regexp.new(node.unescaped, node.options)
    rescue StandardError
      nil
    end

    def class_expectation_holds?(matcher_name, observed, expected)
      return false unless expected.is_a?(String)

      klass = Object.const_get(expected)
      if %w[be_instance_of be_an_instance_of an_instance_of assert_instance_of refute_instance_of].include?(matcher_name)
        observed.instance_of?(klass)
      else
        observed.is_a?(klass)
      end
    rescue NameError
      false
    end

    def prefix_expectation_holds?(matcher_name, observed, expected)
      return false if observed.nil?

      regexp = compiled_expected_regexp(expected)
      if regexp
        return matcher_name.to_s == "end_with" ? observed.end_with?(regexp) : observed.start_with?(regexp)
      end

      if expected.is_a?(Array) || expected.is_a?(String)
        size = expected.length
        slice = matcher_name.to_s == "end_with" ? observed[-size, size] : observed[0, size]
        slice == expected
      else
        element = matcher_name.to_s == "end_with" ? observed[-1] : observed[0]
        element == expected
      end
    rescue ArgumentError, TypeError, NoMethodError
      false
    end

    def empty_expectation_holds?(observed)
      observed.respond_to?(:empty?) && observed.empty?
    end

    def match_expectation_holds?(observed, expected)
      if expected.is_a?(String) && !expected.start_with?("/")
        return observed.respond_to?(:match?) ? observed.match?(expected) : observed.to_s.include?(expected)
      end

      regexp = compiled_expected_regexp(expected)
      return false unless regexp

      observed.respond_to?(:match?) ? observed.match?(regexp) : observed.to_s.match?(regexp)
    rescue StandardError
      false
    end

    def contain_exactly_holds?(observed, expected)
      return false unless observed.is_a?(Array) && expected.is_a?(Array)
      return observed.tally == expected.tally unless expected.any? { |member| matcher_constraint_value?(member) }
      return false unless observed.length == expected.length

      used = Array.new(observed.length, false)
      assign = lambda do |index|
        return true if index == expected.length

        observed.each_index do |slot|
          next if used[slot]
          next unless include_value_holds?(observed[slot], expected[index])

          used[slot] = true
          return true if assign.call(index + 1)

          used[slot] = false
        end
        false
      end
      assign.call(0)
    end

    def have_attributes_holds?(observed, expected, observed_attributes = nil)
      actual = tagged_hash?(observed_attributes) ? observed_attributes : observed
      return false unless tagged_hash?(actual) && tagged_hash?(expected)

      expected["entries"].all? { |pair| include_member?(actual, { "type" => "hash", "entries" => [pair] }) }
    end

    def have_value_matcher?(node)
      node.is_a?(Prism::CallNode) && %i[have_value have_value?].include?(node.name) && !node.block &&
        node.arguments&.arguments&.one?
    end

    def extract_have_value(node)
      return [false, nil] unless have_value_matcher?(node)

      extract_include_literal(node.arguments.arguments.first)
    end

    def have_value_holds?(observed, expected)
      return false unless tagged_hash?(observed)

      observed["entries"].any? { |entry| entry["value"] == expected }
    end

    def observed_attributes_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_attributes") }
      call ? call["observed_attributes"] : nil
    end

    def equality_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :==
      return false unless node.arguments&.arguments&.one? && !node.block

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.name == :be && !receiver.receiver && !receiver.arguments && !receiver.block
    end

    # Identity is stable for Ruby immediate values. Heap literals are rejected
    # because source syntax alone cannot establish object identity at runtime.
    def identity_literal?(value)
      value.nil? || value == true || value == false || value.is_a?(Integer) ||
        (value.is_a?(Hash) && value["type"] == "symbol" && value["name"].is_a?(String))
    end

    def identity_value_holds?(observed, expected)
      if expected.is_a?(Hash) && expected["type"] == "symbol"
        observed == expected
      else
        observed.equal?(expected)
      end
    end

    def exist_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :exist && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?)
    end

    def observed_exist_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_exist") }
      call ? call["observed_exist"] : nil
    end

    def observed_class_name(target)
      name = target.class.name
      name if name.is_a?(String) && !name.empty?
    end

    def observed_ancestors(target)
      target.class.ancestors.filter_map { |mod| mod.name if mod.name.is_a?(String) && !mod.name.empty? }
    end

    def observed_class_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_class") }
      call ? call["observed_class"] : nil
    end

    def observed_ancestors_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_ancestors") }
      call ? call["observed_ancestors"] : nil
    end

    def throw_symbol_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :throw_symbol && !node.block &&
        node.arguments&.arguments&.one?
    end

    def observed_thrown_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_thrown") }
      call ? call["observed_thrown"] : nil
    end

    def yield_control_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :yield_control && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?)
    end

    def yield_once_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :once && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?) &&
        yield_control_matcher?(node.receiver)
    end

    def yield_twice_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :twice && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?) &&
        yield_control_matcher?(node.receiver)
    end

    def yield_at_least_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :at_least && !node.block &&
        node.arguments&.arguments&.one? && yield_control_matcher?(node.receiver)
    end

    def yield_at_most_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :at_most && !node.block &&
        node.arguments&.arguments&.one? && yield_control_matcher?(node.receiver)
    end

    def yield_exactly_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :exactly && !node.block &&
        node.arguments&.arguments&.one? && yield_control_matcher?(node.receiver)
    end

    def yield_count_matcher?(node)
      yield_once_matcher?(node) || yield_twice_matcher?(node) ||
        yield_at_least_matcher?(node) || yield_at_most_matcher?(node) ||
        yield_exactly_matcher?(node)
    end

    def extract_yield_count(node)
      return [true, 1, "once"] if yield_once_matcher?(node)
      return [true, 2, "twice"] if yield_twice_matcher?(node)
      if yield_at_least_matcher?(node)
        ok, value = extract_literal(node.arguments.arguments.first)
        return [ok && value.is_a?(Integer), value, "at_least"]
      end
      if yield_at_most_matcher?(node)
        ok, value = extract_literal(node.arguments.arguments.first)
        return [ok && value.is_a?(Integer), value, "at_most"]
      end
      if yield_exactly_matcher?(node)
        ok, value = extract_literal(node.arguments.arguments.first)
        return [ok && value.is_a?(Integer), value, "exactly"]
      end

      [false, nil, nil]
    end

    def yield_count_holds?(count, modifier, expected)
      count = count.to_i
      case modifier
      when "once" then count == 1
      when "twice" then count == 2
      when "at_least" then expected.is_a?(Integer) && count >= expected
      when "at_most" then expected.is_a?(Integer) && count <= expected
      when "exactly" then expected.is_a?(Integer) && count == expected
      else count.positive?
      end
    end

    def extract_raise_error(node)
      return [false, nil, nil] unless node.is_a?(Prism::CallNode) && node.name == :raise_error && !node.block

      args = node.arguments&.arguments || []
      err_name = args[0] ? args[0].location.slice : "StandardError"
      return [true, err_name, nil] if args.length <= 1
      return [false, err_name, nil] unless args.length == 2
      return [true, err_name, args[1].unescaped] if args[1].is_a?(Prism::StringNode)
      return [true, err_name, args[1].location.slice] if args[1].is_a?(Prism::RegularExpressionNode)

      [false, err_name, nil]
    end

    def raise_message_holds?(expected, observed)
      return observed == expected unless expected.is_a?(String) && expected.start_with?("/")

      match_expectation_holds?(observed.to_s, expected)
    end

    def observed_error_class_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_error_class") }
      call ? call["observed_error_class"] : nil
    end

    def observed_error_message_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_error_message") }
      call ? call["observed_error_message"] : nil
    end

    def observed_change_before_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_change_before") }
      call ? call["observed_change_before"] : nil
    end

    def observed_change_after_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_change_after") }
      call ? call["observed_change_after"] : nil
    end

    def yield_with_args_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :yield_with_args && !node.block &&
        node.arguments && !node.arguments.arguments.empty?
    end

    def yield_with_no_args_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :yield_with_no_args && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?)
    end

    def extract_yield_with_args(node)
      return [false, nil] unless yield_with_args_matcher?(node)

      parsed = node.arguments.arguments.map { |arg| extract_literal(arg) }
      return [false, nil] unless parsed.all?(&:first)

      [true, parsed.map(&:last)]
    end

    def output_stdout_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :to_stdout && !node.block
      return false unless node.arguments.nil? || node.arguments.arguments.empty?

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.name == :output && !receiver.block &&
        receiver.arguments&.arguments&.one?
    end

    def extract_output_stdout(node)
      return [false, nil] unless output_stdout_matcher?(node)

      extract_literal(node.receiver.arguments.arguments.first)
    end

    def output_stderr_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :to_stderr && !node.block
      return false unless node.arguments.nil? || node.arguments.arguments.empty?

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.name == :output && !receiver.block &&
        receiver.arguments&.arguments&.one?
    end

    def extract_output_stderr(node)
      return [false, nil] unless output_stderr_matcher?(node)

      extract_literal(node.receiver.arguments.arguments.first)
    end

    def observed_yield_count_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_yield_count") }
      call ? call["observed_yield_count"] : nil
    end

    def observed_yielded_args_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_yielded_args") }
      call ? call["observed_yielded_args"] : nil
    end

    def observed_output_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_output") }
      call ? call["observed_output"] : nil
    end

    def extract_numeric(node)
      ok, val = extract_literal(node)
      return [true, val] if ok && val.is_a?(Integer)
      return [true, node.value] if node.is_a?(Prism::FloatNode)

      [false, nil]
    end

    def within_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :of && !node.block
      return false unless node.arguments&.arguments&.one?

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.name == :be_within && !receiver.block &&
        receiver.arguments&.arguments&.one?
    end

    def extract_within(node)
      return [false, nil] unless within_matcher?(node)

      delta_ok, delta = extract_numeric(node.receiver.arguments.arguments.first)
      center_ok, center = extract_numeric(node.arguments.arguments.first)
      delta_ok && center_ok ? [true, { "delta" => delta, "expected" => center }] : [false, nil]
    end

    def within_holds?(observed, expected)
      return false unless observed.is_a?(Numeric) && expected.is_a?(Hash)
      return false unless expected["delta"].is_a?(Numeric) && expected["expected"].is_a?(Numeric)

      (observed - expected["expected"]).abs <= expected["delta"]
    end

    def percent_within_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :percent_of && !node.block
      return false unless node.arguments&.arguments&.one?

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.name == :be_within && !receiver.block &&
        receiver.arguments&.arguments&.one?
    end

    def extract_percent_within(node)
      return [false, nil] unless percent_within_matcher?(node)

      percent_ok, percent = extract_numeric(node.receiver.arguments.arguments.first)
      center_ok, center = extract_numeric(node.arguments.arguments.first)
      percent_ok && center_ok ? [true, { "percent" => percent, "expected" => center }] : [false, nil]
    end

    def percent_within_holds?(observed, expected)
      return false unless observed.is_a?(Numeric) && expected.is_a?(Hash)
      return false unless expected["percent"].is_a?(Numeric) && expected["expected"].is_a?(Numeric)
      return false unless expected["percent"] >= 0

      (observed - expected["expected"]).abs <= (expected["expected"] * expected["percent"] / 100.0).abs
    end

    def change_by_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :by && !node.block &&
        node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :change &&
        node.arguments&.arguments&.one?
    end

    def change_at_least_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :by_at_least && !node.block &&
        node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :change &&
        node.arguments&.arguments&.one?
    end

    def change_at_most_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :by_at_most && !node.block &&
        node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :change &&
        node.arguments&.arguments&.one?
    end

    def change_to_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :to && !node.block &&
        node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :change &&
        node.arguments&.arguments&.one?
    end

    def change_from_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :from && !node.block &&
        node.receiver.is_a?(Prism::CallNode) && node.receiver.name == :change &&
        node.arguments&.arguments&.one?
    end

    def change_from_to_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :to && !node.block
      return false unless node.arguments&.arguments&.one?

      from_node = node.receiver
      from_node.is_a?(Prism::CallNode) && from_node.name == :from && !from_node.block &&
        from_node.arguments&.arguments&.one? &&
        from_node.receiver.is_a?(Prism::CallNode) && from_node.receiver.name == :change
    end

    def extract_change_from_to(node)
      return [false, nil] unless change_from_to_matcher?(node)

      from_ok, from_val = extract_literal(node.receiver.arguments.arguments.first)
      to_ok, to_val = extract_literal(node.arguments.arguments.first)
      from_ok && to_ok ? [true, { "from" => from_val, "to" => to_val }] : [false, nil]
    end

    def compound_matcher?(node)
      node.is_a?(Prism::CallNode) && %i[and or].include?(node.name) && !node.block &&
        node.receiver.is_a?(Prism::CallNode) && node.arguments&.arguments&.one? &&
        node.arguments.arguments.first.is_a?(Prism::CallNode)
    end

    def extract_matcher_constraint(node)
      return [false, nil] unless node.is_a?(Prism::CallNode)

      if compound_matcher?(node)
        left_ok, left = extract_matcher_constraint(node.receiver)
        right_ok, right = extract_matcher_constraint(node.arguments.arguments.first)
        return [false, nil] unless left_ok && right_ok

        return [true, { "op" => node.name.to_s, "left" => left, "right" => right }]
      end

      if respond_to_matcher?(node)
        ok, expected = extract_respond_to(node)
        return ok ? [true, { "name" => "respond_to", "expected" => expected }] : [false, nil]
      end

      name = node.name.to_s
      args = node.arguments&.arguments || []
      if %w[eq eql be].include?(name) && args.one?
        ok, expected = extract_literal(args.first)
        return ok ? [true, { "name" => name, "expected" => expected }] : [false, nil]
      end
      if name == "equal" && args.one?
        ok, expected = extract_literal(args.first)
        ok &&= identity_literal?(expected)
        return ok ? [true, { "name" => "equal", "expected" => expected }] : [false, nil]
      end
      if %w[be_truthy be_falsey be_falsy].include?(name) && args.empty? && !node.block
        return [true, { "name" => name, "expected" => name == "be_truthy" }]
      end
      if name == "be_nil" && args.empty? && !node.block
        return [true, { "name" => "be_nil", "expected" => nil }]
      end
      if name == "respond_to"
        ok, expected = extract_respond_to(node)
        return ok ? [true, { "name" => name, "expected" => expected }] : [false, nil]
      end
      if INCLUDE_MATCHERS.include?(name)
        ok, members = extract_include_members(node)
        return ok ? [true, { "name" => "include", "expected" => members }] : [false, nil]
      end
      if PREFIX_MATCHERS.include?(name)
        ok, expected = extract_prefix_expected_args(args)
        return ok ? [true, { "name" => name, "expected" => expected }] : [false, nil]
      end
      if name == "be_empty" && args.empty? && !node.block
        return [true, { "name" => "be_empty", "expected" => true }]
      end
      if name == "match" && args.one?
        ok, expected = extract_regexp(args.first)
        return ok ? [true, { "name" => "match", "expected" => expected }] : [false, nil]
      end
      if COLLECTION_MATCHERS.include?(name)
        ok, expected = extract_collection_members(node)
        return ok ? [true, { "name" => name, "expected" => expected }] : [false, nil]
      end
      if within_matcher?(node)
        ok, expected = extract_within(node)
        return ok ? [true, { "name" => "be_within", "expected" => expected }] : [false, nil]
      end
      if percent_within_matcher?(node)
        ok, expected = extract_percent_within(node)
        return ok ? [true, { "name" => "be_within", "modifier" => "percent_of", "expected" => expected }] : [false, nil]
      end
      if predicate_matcher?(node)
        return [true, { "name" => name, "expected" => true }]
      end
      if all_matcher?(node)
        ok, inner = extract_all(node)
        return ok ? [true, { "name" => "all", "expected" => inner }] : [false, nil]
      end
      if between_matcher?(node)
        ok, expected = extract_between(node)
        return ok ? [true, { "name" => "be_between", "expected" => expected }] : [false, nil]
      end
      if respond_to_matcher?(node)
        ok, expected = extract_respond_to(node)
        return ok ? [true, { "name" => "respond_to", "expected" => expected }] : [false, nil]
      end
      if cover_matcher?(node)
        ok, expected = extract_literal(args.first)
        return ok ? [true, { "name" => "cover", "expected" => expected }] : [false, nil]
      end
      if frozen_matcher?(node)
        return [true, { "name" => "be_frozen", "expected" => true }]
      end
      if have_key_matcher?(node)
        ok, expected = extract_have_key(node)
        return ok ? [true, { "name" => "have_key", "expected" => expected }] : [false, nil]
      end
      if have_value_matcher?(node)
        ok, expected = extract_have_value(node)
        return ok ? [true, { "name" => "have_value", "expected" => expected }] : [false, nil]
      end

      [false, nil]
    end

    def extract_compound(node)
      return [false, nil] unless compound_matcher?(node)

      extract_matcher_constraint(node)
    end

    def predicate_matcher?(node)
      node.is_a?(Prism::CallNode) && %i[be_odd be_even be_positive be_negative be_zero].include?(node.name) && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?)
    end

    def all_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :all && !node.block &&
        node.arguments&.arguments&.one? && node.arguments.arguments.first.is_a?(Prism::CallNode)
    end

    def extract_all(node)
      return [false, nil] unless all_matcher?(node)

      extract_matcher_constraint(node.arguments.arguments.first)
    end

    def integer_predicate_holds?(name, observed)
      return false unless observed.is_a?(Integer)

      case name
      when "be_odd" then observed.odd?
      when "be_even" then observed.even?
      when "be_positive" then observed.positive?
      when "be_negative" then observed.negative?
      when "be_zero" then observed.zero?
      else false
      end
    end

    def all_holds?(observed, constraint)
      return false unless observed.is_a?(Array)

      observed.all? { |item| matcher_constraint_holds?(item, constraint) }
    end

    def between_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :be_between && !node.block &&
        node.arguments&.arguments&.length == 2
    end

    def between_exclusive_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :exclusive && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?) &&
        between_matcher?(node.receiver)
    end

    def extract_between(node)
      exclusive = between_exclusive_matcher?(node)
      between_node = exclusive ? node.receiver : node
      return [false, nil] unless between_matcher?(between_node)

      min_ok, min = extract_literal(between_node.arguments.arguments[0])
      max_ok, max = extract_literal(between_node.arguments.arguments[1])
      same_ordered_type = min.class == max.class && (min.is_a?(Integer) || min.is_a?(String))
      finite_float_bounds = min.is_a?(Numeric) && max.is_a?(Numeric) &&
                            [min, max].all? { |value| value.is_a?(Integer) || (value.is_a?(Float) && value.finite?) }
      return [false, nil] unless min_ok && max_ok && (same_ordered_type || finite_float_bounds)

      [true, { "min" => min, "max" => max, "exclusive" => exclusive }]
    end

    def between_holds?(observed, expected)
      return false unless expected.is_a?(Hash)

      min = expected["min"]
      max = expected["max"]
      same_ordered_type = observed.class == min.class && min.class == max.class
      finite_numeric_values = [observed, min, max].all? do |value|
        value.is_a?(Integer) || (value.is_a?(Float) && value.finite?)
      end
      return false unless same_ordered_type || finite_numeric_values

      expected["exclusive"] == true ? (min < observed && observed < max) : (min <= observed && observed <= max)
    end

    def respond_to_matcher_parts(node)
      return [nil, nil] unless node.is_a?(Prism::CallNode) && !node.block

      constraints = { "min_arity" => nil, "max_arity" => nil, "keywords" => [], "arbitrary_keywords" => false, "unlimited_arguments" => false }
      loop do
        break unless node.is_a?(Prism::CallNode) && !node.block

        args = node.arguments&.arguments || []
        case node.name
        when :argument, :arguments
          return [nil, nil] unless args.empty?
        when :with
          return [nil, nil] unless args.one?
          return [nil, nil] unless constraints["min_arity"].nil?

          if args.first.is_a?(Prism::IntegerNode) && args.first.value >= 0
            constraints["min_arity"] = args.first.value
            constraints["max_arity"] = args.first.value
          elsif args.first.is_a?(Prism::RangeNode) && !args.first.left.nil? && !args.first.right.nil?
            lower_ok, lower = extract_literal(args.first.left)
            upper_ok, upper = extract_literal(args.first.right)
            return [nil, nil] unless lower_ok && upper_ok && lower.is_a?(Integer) && upper.is_a?(Integer) && lower >= 0

            upper -= 1 if args.first.exclude_end?
            return [nil, nil] if upper < lower

            constraints["min_arity"] = lower
            constraints["max_arity"] = upper
          else
            return [nil, nil]
          end
        when :with_keywords, :and_keywords
          return [nil, nil] unless args.all? { |arg| arg.is_a?(Prism::SymbolNode) }
          return [nil, nil] unless constraints["keywords"].empty?

          constraints["keywords"] = args.map { |arg| arg.unescaped.to_s }
        when :with_any_keywords, :and_any_keywords
          return [nil, nil] unless args.empty? && !constraints["arbitrary_keywords"]

          constraints["arbitrary_keywords"] = true
        when :with_unlimited_arguments, :and_unlimited_arguments
          return [nil, nil] unless args.empty? && !constraints["unlimited_arguments"]

          constraints["unlimited_arguments"] = true
        else
          break
        end
        node = node.receiver
      end
      return [nil, nil] unless node.is_a?(Prism::CallNode) && node.name == :respond_to && !node.block &&
                               node.arguments&.arguments&.any? &&
                               node.arguments.arguments.all? { |argument| argument.is_a?(Prism::SymbolNode) }

      [node, constraints]
    end

    def respond_to_matcher?(node)
      !respond_to_matcher_parts(node).first.nil?
    end

    def extract_respond_to(node)
      matcher_node, constraints = respond_to_matcher_parts(node)
      return [false, nil] unless matcher_node

      values = matcher_node.arguments.arguments.map { |argument| extract_literal(argument) }
      return [false, nil] unless values.all?(&:first)

      names = values.map(&:last)
      signature = constraints.values.any? { |value| value != nil && value != [] && value != false }
      expected = unless signature
                   names.one? ? names.first : names
                 end
      expected = { "type" => "respond_to_signature", "names" => names }.merge(constraints) if signature
      [true, expected]
    end

    def respond_to_holds?(observed, expected)
      ruby = deserialize_observed(observed)
      return false if ruby.equal?(:unserializable)

      signature = expected.is_a?(Hash) && expected["type"] == "respond_to_signature"
      names = if signature
                expected["names"]
              else
                expected.is_a?(Array) ? expected : [expected]
              end
      return false unless names.is_a?(Array)

      names.all? do |entry|
        name = entry.is_a?(Hash) && entry["type"] == "symbol" ? entry["name"] : entry
        name.is_a?(String) && ruby.respond_to?(name.to_sym) &&
          (!signature || method_matches_respond_to_signature?(ruby, name.to_sym, expected))
      end
    end

    def method_accepts_argument_count?(object, name, count, require_no_keywords: true)
      return false unless count.is_a?(Integer) && count >= 0

      parameters = object.method(name).parameters
      required = parameters.count { |kind, _| kind == :req }
      optional = parameters.count { |kind, _| kind == :opt }
      rest = parameters.any? { |kind, _| kind == :rest }
      required_keywords = parameters.any? { |kind, _| kind == :keyreq }
      count >= required && (rest || count <= required + optional) && (!require_no_keywords || !required_keywords)
    rescue NameError
      false
    end

    def method_matches_respond_to_signature?(object, name, expected)
      method_signature_parameters_match?(object.method(name).parameters, expected)
    rescue NameError
      false
    end

    def method_signature_parameters_match?(parameters, expected)
      return false unless expected.is_a?(Hash) && parameters.is_a?(Array)
      return false unless expected["min_arity"].nil? || (expected["min_arity"].is_a?(Integer) && expected["min_arity"] >= 0)
      return false unless expected["max_arity"].nil? || (expected["max_arity"].is_a?(Integer) && expected["max_arity"] >= 0)
      return false if expected["min_arity"] && expected["max_arity"] && expected["max_arity"] < expected["min_arity"]

      keywords = expected.fetch("keywords", [])
      return false unless keywords.is_a?(Array) && keywords.all? { |keyword| keyword.is_a?(String) }
      return false unless %w[arbitrary_keywords unlimited_arguments].all? { |key| [nil, true, false].include?(expected[key]) }
      return false unless parameters.all? do |kind, parameter|
        %i[req opt rest keyreq key keyrest block nokey].include?(kind) && (parameter.nil? || parameter.is_a?(Symbol))
      end

      constrained = expected["min_arity"] || expected.fetch("keywords", []).any? || expected["arbitrary_keywords"] || expected["unlimited_arguments"]
      return true unless constrained

      count = expected["min_arity"] || 0
      max_count = expected["max_arity"] || count
      required = parameters.count { |kind, _| kind == :req }
      optional = parameters.count { |kind, _| kind == :opt }
      rest = parameters.any? { |kind, _| kind == :rest }
      return false if count < required || (!rest && max_count > required + optional)

      required_keywords = parameters.filter_map { |kind, keyword| keyword.to_s if kind == :keyreq }
      accepted_keywords = parameters.filter_map { |kind, keyword| keyword.to_s if %i[key keyreq].include?(kind) }
      keyword_rest = parameters.any? { |kind, _| kind == :keyrest }
      return false if required_keywords.any? && expected.fetch("keywords", []).empty? && !expected["arbitrary_keywords"]
      return false unless (required_keywords - expected.fetch("keywords", [])).empty?
      return false if (expected.fetch("keywords", []) - accepted_keywords).any? && !keyword_rest
      return false if expected["arbitrary_keywords"] && !keyword_rest
      return false if expected["unlimited_arguments"] && parameters.none? { |kind, _| kind == :rest }

      true
    end

    def observed_method_signatures_from_calls(calls)
      call = Array(calls).find { |item| item["observed_method_signatures"].is_a?(Array) }
      call ? call["observed_method_signatures"] : nil
    end

    def respond_to_signature_snapshot_holds?(snapshot, expected)
      return false unless snapshot.is_a?(Array) && expected.is_a?(Hash) && expected["type"] == "respond_to_signature"
      names = expected["names"]
      return false unless names.is_a?(Array) && !names.empty?
      return false unless snapshot.all? do |entry|
        entry.is_a?(Hash) && entry["name"].is_a?(String) && [true, false].include?(entry["responds"]) &&
          (entry["parameters"].nil? || (entry["parameters"].is_a?(Array) && entry["parameters"].all? do |parameter|
            parameter.is_a?(Array) && parameter.length == 2 &&
              %w[req opt rest keyreq key keyrest block nokey].include?(parameter[0]) &&
              (parameter[1].nil? || parameter[1].is_a?(String))
          end))
      end

      names.all? do |entry|
        name = entry.is_a?(Hash) ? entry["name"] : entry
        next false unless name.is_a?(String)

        observed = snapshot.find { |item| item["name"] == name }
        observed && observed["responds"] == true && observed["parameters"].is_a?(Array) &&
          method_signature_parameters_match?(observed["parameters"].map { |kind, parameter| [kind.to_sym, parameter&.to_sym] }, expected)
      end
    end

    def deserialize_observed(observed)
      case observed
      when Integer, String, TrueClass, FalseClass, NilClass, Array
        observed
      when Hash
        return observed["name"].to_sym if observed["type"] == "symbol" && observed["name"].is_a?(String)

        :unserializable
      else
        :unserializable
      end
    end

    def cover_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :cover && !node.block &&
        node.arguments&.arguments&.one?
    end

    def extract_range(node)
      return [false, nil] unless node.is_a?(Prism::RangeNode)

      left_ok, left = extract_literal(node.left)
      right_ok, right = extract_literal(node.right)
      return [false, nil] unless left_ok && right_ok && left.is_a?(Integer) && right.is_a?(Integer)

      [true, { "type" => "range", "begin" => left, "end" => right, "exclusive" => node.exclude_end? }]
    end

    def cover_holds?(observed, expected)
      return false unless observed.is_a?(Hash) && observed["type"] == "range" && expected.is_a?(Integer)

      lo = observed["begin"]
      hi = observed["end"]
      return false unless lo.is_a?(Integer) && hi.is_a?(Integer)

      lo <= expected && (observed["exclusive"] == true ? expected < hi : expected <= hi)
    end

    def frozen_matcher?(node)
      node.is_a?(Prism::CallNode) && node.name == :be_frozen && !node.block &&
        (node.arguments.nil? || node.arguments.arguments.empty?)
    end

    def have_key_matcher?(node)
      node.is_a?(Prism::CallNode) && %i[have_key have_key?].include?(node.name) && !node.block &&
        node.arguments&.arguments&.one?
    end

    def extract_have_key(node)
      return [false, nil] unless have_key_matcher?(node)

      extract_include_literal(node.arguments.arguments.first)
    end

    def have_key_holds?(observed, expected)
      return false unless tagged_hash?(observed)

      observed["entries"].any? { |entry| entry["key"] == expected }
    end

    def comparison_holds?(observed, expected, operator)
      return false unless observed.is_a?(Integer) && expected.is_a?(Integer)

      case operator
      when ">" then observed > expected
      when ">=" then observed >= expected
      when "<" then observed < expected
      when "<=" then observed <= expected
      else false
      end
    end

    def observed_frozen_from_calls(calls)
      call = Array(calls).find { |item| item.key?("observed_frozen") }
      call ? call["observed_frozen"] : nil
    end

    def matcher_constraint_holds?(observed, constraint)
      return false unless constraint.is_a?(Hash)

      if %w[and or].include?(constraint["op"])
        left = matcher_constraint_holds?(observed, constraint["left"])
        right = matcher_constraint_holds?(observed, constraint["right"])
        return constraint["op"] == "and" ? left && right : left || right
      end

      name = constraint["name"]
      expected = constraint["expected"]
      case name
      when "eq" then observed == expected
      when "be" then observed.equal?(expected)
      when "eql" then observed.eql?(expected)
      when "equal" then identity_value_holds?(observed, expected)
      when "be_truthy" then ruby_truthy?(observed)
      when "be_falsey", "be_falsy" then !ruby_truthy?(observed)
      when "be_nil" then observed.nil?
      when "include" then include_expectation_holds?(observed, expected, "to")
      when "start_with", "end_with" then prefix_expectation_holds?(name, observed, expected)
      when "be_empty" then empty_expectation_holds?(observed)
      when "match" then match_expectation_holds?(observed, expected)
      when "contain_exactly", "match_array", "containing_exactly", "a_collection_containing_exactly"
        contain_exactly_holds?(observed, expected)
      when "be_within" then constraint["modifier"] == "percent_of" ? percent_within_holds?(observed, expected) : within_holds?(observed, expected)
      when "be_odd", "be_even", "be_positive", "be_negative", "be_zero" then integer_predicate_holds?(name, observed)
      when "all" then all_holds?(observed, expected)
      when "be_between" then between_holds?(observed, expected)
      when "respond_to" then respond_to_holds?(observed, expected)
      when "cover" then cover_holds?(observed, expected)
      when "have_key" then have_key_holds?(observed, expected)
      when "have_value" then have_value_holds?(observed, expected)
      else false
      end
    end

    def symbol_literal(name)
      { "type" => "symbol", "name" => name }
    end

    def extract_include_literal(node)
      return [true, symbol_literal(node.unescaped)] if node.is_a?(Prism::SymbolNode)

      extract_literal(node)
    end

    def extract_include_hash(node)
      return [false, nil] unless node.is_a?(Prism::KeywordHashNode) || node.is_a?(Prism::HashNode)

      entries = []
      node.elements.each do |element|
        return [false, nil] unless element.is_a?(Prism::AssocNode)

        key_ok, key = extract_include_literal(element.key)
        value_ok, value = extract_include_member_value(element.value)
        return [false, nil] unless key_ok && value_ok

        entries << { "key" => key, "value" => value }
      end
      entries.empty? ? [false, nil] : [true, { "type" => "hash", "entries" => entries }]
    end

    def extract_include_members(node)
      args = node.arguments&.arguments || []
      return [false, nil] if args.empty?

      members = []
      args.each do |arg|
        if arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode)
          ok, hash = extract_include_hash(arg)
          return [false, nil] unless ok

          members << hash
        else
          ok, member = extract_include_member_value(arg)
          return [false, nil] unless ok

          members << member
        end
      end
      [true, members]
    end

    def include_members_for(expectation)
      members = expectation["expected_members"]
      return members if members.is_a?(Array)

      [expectation["expected_value"]]
    end

    def tagged_hash?(observed)
      observed.is_a?(Hash) && observed["type"] == "hash" && observed["entries"].is_a?(Array)
    end

    def matcher_constraint_value?(value)
      value.is_a?(Hash) && value["type"] == "matcher" && value["constraint"].is_a?(Hash)
    end

    def extract_include_member_value(node)
      if node.is_a?(Prism::CallNode)
        ok, constraint = extract_matcher_constraint(node)
        return ok ? [true, { "type" => "matcher", "constraint" => constraint }] : [false, nil]
      end

      extract_include_literal(node)
    end

    def include_value_holds?(observed, expected)
      return matcher_constraint_holds?(observed, expected["constraint"]) if matcher_constraint_value?(expected)

      observed == expected
    end

    def include_member?(observed, member)
      case observed
      when Array
        if matcher_constraint_value?(member)
          observed.any? { |item| matcher_constraint_holds?(item, member["constraint"]) }
        else
          observed.include?(member)
        end
      when String then member.is_a?(String) && observed.include?(member)
      when Hash
        return false unless tagged_hash?(observed)
        if tagged_hash?(member)
          member["entries"].all? do |want|
            observed["entries"].any? { |got| got["key"] == want["key"] && include_value_holds?(got["value"], want["value"]) }
          end
        else
          observed["entries"].any? { |entry| entry["key"] == member }
        end
      else false
      end
    end

    def include_expectation_holds?(observed, members, polarity)
      present = Array(members).map { |member| include_member?(observed, member) }
      polarity == "not_to" ? present.none? : present.all?
    end

    def extract_collection_members(node)
      args = node.arguments&.arguments || []
      if node.name == :match_array
        return [false, nil] unless args.one? && args.first.is_a?(Prism::ArrayNode)

        parsed = args.first.elements.map { |element| extract_include_member_value(element) }
        parsed.all?(&:first) ? [true, parsed.map(&:last)] : [false, nil]
      else
        parsed = args.map { |arg| extract_include_member_value(arg) }
        parsed.all?(&:first) ? [true, parsed.map(&:last)] : [false, nil]
      end
    end

    def order_matcher?(node)
      return false unless node.is_a?(Prism::CallNode) && ORDER_OPERATORS.include?(node.name.to_s)
      return false unless node.arguments&.arguments&.one? && !node.block

      receiver = node.receiver
      receiver.is_a?(Prism::CallNode) && receiver.name == :be && !receiver.receiver && !receiver.arguments && !receiver.block
    end

    def sample_eligible?(operation, expected, truthiness: false)
      return false unless operation.is_a?(Prism::CallNode) && !operation.block
      return false unless truthiness || expected

      Array(operation.arguments&.arguments).all? do |arg|
        arg.is_a?(Prism::LocalVariableReadNode) || extract_literal(arg).first
      end
    end

    def unless_observed_value(locals, operation)
      raw = operation["raw"].to_s
      if raw.match?(/\A[a-z_]\w*\z/) && locals.key?(raw)
        return [locals[raw], true]
      end

      receiver = operation["receiver"]
      if receiver.is_a?(String) && receiver.match?(/\A[a-z_]\w*\z/) && operation["method"] == "[]" &&
         operation["all_args_literal"] && locals[receiver].is_a?(Hash)
        key = operation["args"].first
        value = locals[receiver][key]
        value = locals[receiver][key.to_s] if value.nil? && !locals[receiver].key?(key)
        return [value, true] if value.nil? || value.is_a?(Integer) || value.is_a?(String) || value == true || value == false
        return [value, true] if value.is_a?(Array) || value.is_a?(Hash)

        [nil, false]
      end

      [nil, false]
    end

    def equality_predicate_checks(node)
      unless_predicate_checks(node).filter_map do |check|
        [check["node"], check["expected"]] if check["matcher"] == "unless_equal"
      end
    end

    def unless_predicate_checks(node)
      if node.is_a?(Prism::ParenthesesNode) && node.body.is_a?(Prism::StatementsNode) && node.body.body.one?
        return unless_predicate_checks(node.body.body.first)
      end
      return unless_predicate_checks(node.left) + unless_predicate_checks(node.right) if node.is_a?(Prism::AndNode)
      return [] if node.nil?

      if node.is_a?(Prism::CallNode) && node.name == :== && node.arguments&.arguments&.one?
        expected_ok, expected = extract_literal(node.arguments.arguments.first)
        if expected_ok
          return [{ "matcher" => "unless_equal", "node" => node, "expected" => expected,
                    "operation" => extract_operation(node.receiver) }]
        end
      end

      [{ "matcher" => "unless_truthy", "node" => node, "expected" => true,
         "operation" => extract_operation(node) }]
    end

    def unless_matcher?(name)
      %w[unless_equal unless_truthy].include?(name)
    end

    def ruby_truthy?(value)
      value != false && !value.nil?
    end

    def extract_operation(expr)
      unless expr.is_a?(Prism::CallNode)
        return { "receiver" => nil, "method" => nil, "args" => [], "all_args_literal" => false, "raw" => expr&.location&.slice }
      end

      raw_args = expr.arguments ? expr.arguments.arguments : []
      parsed_args = raw_args.map { |a| RSpecExpectationExtractor.extract_literal(a) }
      {
        "receiver" => expr.receiver&.location&.slice,
        "method" => expr.name.to_s,
        "args" => parsed_args.map(&:last),
        "all_args_literal" => parsed_args.all?(&:first),
        "raw" => expr.location.slice
      }
    end

    CHECKOUT = File.expand_path("../..", __dir__)

    def source_reference(path)
      return path if path.nil? || path.empty?

      File.expand_path(path).delete_prefix("#{CHECKOUT}/")
    end

    # Example-group identity must distinguish files with the same basename.
    # Keep checkout paths readable and use an opaque directory digest elsewhere
    # so external absolute paths do not enter artifacts.
    def source_identity(path)
      expanded = File.expand_path(path)
      return File.basename(expanded) if expanded.start_with?("#{CHECKOUT}/")

      directory_digest = Digest::SHA256.hexdigest(File.dirname(expanded))[0, 16]
      "external/#{directory_digest}/#{File.basename(expanded)}"
    end

    def extractor_source_digest
      Digest::SHA256.file(__FILE__).hexdigest
    end

    def runtime_trace_path(path)
      return path unless path.is_a?(String) && !path.empty?

      expanded = File.expand_path(path)
      if expanded.start_with?("#{CHECKOUT}/")
        expanded.delete_prefix("#{CHECKOUT}/")
      else
        "external/#{File.basename(expanded)}"
      end
    end

    def runtime_trace_example_id(value)
      return value unless value.is_a?(String)

      match = /\A(.*?)(\[(?:\d+:)*\d+\])\z/.match(value)
      return value unless match

      "#{runtime_trace_path(match[1])}#{match[2]}"
    end

    def sanitize_runtime_trace(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, nested), result|
          result[key] = if %w[file file_path absolute_path].include?(key.to_s)
                          runtime_trace_path(nested)
                        elsif key.to_s == "id" && nested.is_a?(String)
                          runtime_trace_example_id(nested)
                        else
                          sanitize_runtime_trace(nested)
                        end
        end
      when Array
        value.map { |nested| sanitize_runtime_trace(nested) }
      else
        value
      end
    end

    def normalize_source_path(path)
      expanded = File.expand_path(path.to_s, CHECKOUT)
      expanded = File.realpath(expanded) if File.exist?(expanded)
      Gem.win_platform? ? expanded.tr("\\", "/").downcase : expanded
    end

    def expectation_source_key(expectation)
      location = expectation["source_location"] || {}
      [normalize_source_path(location["file"]), location["line"].to_i]
    end

    def unique_same_line_calls(expectations, calls)
      candidates = expectations.map do |exp|
        operation = exp["operation"]
        return unless operation
        return unless operation["all_args_literal"] || exp.dig("matcher", "name") == "respond_to"

        matches = calls.select do |call|
          sample = call["sample"]
          if exp.dig("matcher", "name") == "respond_to"
            next false unless runtime_respond_to_call_matches_expectation?(call, exp)
          else
            next false unless sample && sample["args"] == operation["args"] && sample["expected"] == exp["expected_value"]
          end

          if call["verb"] == "assert"
            call["matcher_class"] == exp.dig("matcher", "name")
          else
            polarity = call["verb"] == "to" ? "to" : "not_to"
            matcher_class = if exp.dig("matcher", "name") == "respond_to"
                              "RSpec::Matchers::BuiltIn::RespondTo"
                            else
                              matcher_constant = exp.dig("matcher", "name").split("_").map(&:capitalize).join
                              "RSpec::Matchers::BuiltIn::#{matcher_constant}"
                            end
            exp.dig("matcher", "polarity") == polarity &&
              call["matcher_class"] == matcher_class
          end
        end
        return if matches.empty?

        matches
      end

      return unless candidates.flatten.uniq(&:object_id).size == expectations.length

      pairs = Array.new(expectations.length)
      assign = lambda do |index, used|
        return true if index == expectations.length

        candidates[index].each do |call|
          next if used.include?(call.object_id)

          pairs[index] = call
          return true if assign.call(index + 1, used | [call.object_id])
        end
        false
      end

      return unless assign.call(0, [])
      return unless pairs.uniq(&:object_id).size == expectations.length

      pairs
    end

    def runtime_respond_to_signature_value(signature)
      return unless signature.is_a?(Hash) && signature["names"].is_a?(Array)

      names = signature["names"].map { |name| { "type" => "symbol", "name" => name } }
      arity = signature["arity"]
      min_arity = max_arity = nil
      if arity.is_a?(Integer) && arity >= 0
        min_arity = max_arity = arity
      elsif arity.is_a?(Hash) && arity["begin"].is_a?(Integer) && arity["end"].is_a?(Integer)
        min_arity = arity["begin"]
        max_arity = arity["exclusive"] == true ? arity["end"] - 1 : arity["end"]
      elsif !arity.nil?
        return
      end
      keywords = signature["keywords"]
      return unless keywords.is_a?(Array) && keywords.all? { |keyword| keyword.is_a?(String) }

      constrained = !arity.nil? || keywords.any? || signature["arbitrary_keywords"] == true || signature["unlimited_arguments"] == true
      return names.one? ? names.first : names unless constrained

      {
        "type" => "respond_to_signature", "names" => names,
        "min_arity" => min_arity, "max_arity" => max_arity,
        "keywords" => keywords,
        "arbitrary_keywords" => signature["arbitrary_keywords"] == true,
        "unlimited_arguments" => signature["unlimited_arguments"] == true
      }
    end

    def runtime_respond_to_call_matches_expectation?(call, expectation)
      return false unless call["matcher_class"] == "RSpec::Matchers::BuiltIn::RespondTo"

      polarity = call["verb"] == "to" ? "to" : "not_to"
      polarity == expectation.dig("matcher", "polarity") &&
        runtime_respond_to_signature_value(call["observed_respond_to_signature"]) == expectation["expected_value"]
    end

    def runtime_call_matches_static_matcher?(call, expectation)
      matcher = expectation.dig("matcher", "name").to_s
      if call["verb"] == "assert"
        return call["matcher_class"] == matcher
      end

      constant = matcher.split("_").map(&:capitalize).join
      polarity = call["verb"] == "to" ? "to" : "not_to"
      call["matcher_class"] == "RSpec::Matchers::BuiltIn::#{constant}" &&
        expectation.dig("matcher", "polarity") == polarity
    end

    def map_expectations_to_runtime(static_expects, runtime_calls, complete)
      results = Array.new(static_expects.length)
      unless complete
        return [Array.new(static_expects.length) { { "calls" => [], "status" => "unknown" } }, runtime_calls.length]
      end
      static_by_key = static_expects.each_index.group_by do |idx|
        expectation_source_key(static_expects[idx])
      end
      runtime_by_key = runtime_calls.group_by do |call|
        site = call["call_site"] || {}
        [normalize_source_path(site["file"]), site["line"].to_i]
      end

      static_by_key.each do |key, indices|
        calls = runtime_by_key[key] || []
        if calls.empty?
          indices.each do |idx|
            results[idx] = { "calls" => [], "status" => complete ? "not_reached" : "unknown" }
          end
        elsif indices.length == 1 && static_expects[indices.first].dig("matcher", "name") != "respond_to"
          results[indices.first] = { "calls" => calls, "status" => "matched" }
        elsif !indices.empty? && calls.length % indices.length == 0 &&
              indices.all? { |idx| RSpecExpectationExtractor.unless_matcher?(static_expects[idx].dig("matcher", "name")) } &&
              calls.all? { |call| RSpecExpectationExtractor.unless_matcher?(call["matcher_class"]) }
          indices.each_with_index do |idx, offset|
            grouped = calls.each_slice(indices.length).map { |slice| slice[offset] }
            results[idx] = { "calls" => grouped, "status" => "matched" }
          end
        elsif !indices.empty? && calls.length == indices.length &&
              indices.each_with_index.all? { |idx, offset| runtime_call_matches_static_matcher?(calls[offset], static_expects[idx]) }
          indices.each_with_index do |idx, offset|
            results[idx] = { "calls" => [calls[offset]], "status" => "matched" }
          end
        else
          indices.each do |idx|
            results[idx] = { "calls" => calls, "status" => "ambiguous" }
          end
        end
      end

      unmatched = runtime_calls.count do |call|
        site = call["call_site"] || {}
        !static_by_key.key?([normalize_source_path(site["file"]), site["line"].to_i])
      end
      [results, unmatched]
    end

    def build_runtime_evidence(expectation, calls, ctx)
      calls.each_with_index.map do |call, idx|
        site = call["call_site"] || {}
        {
          "execution_id" => "#{ctx[:runtime_example_id]}:#{expectation['expectation_id']}:call#{idx + 1}",
          "runtime_example_id" => ctx[:runtime_example_id],
          "example_id" => ctx[:example_id],
          "expectation_id" => expectation["expectation_id"],
          "revision" => ctx[:revision],
          "source_digest" => ctx[:source_digest],
          "trace_digest" => ctx[:trace_digest],
          "call_site" => { "file" => source_reference(site["file"]), "line" => site["line"] },
          "syntax_node" => {
            "id" => expectation["expectation_id"],
            "location" => expectation["source_location"]
          },
          "attempt" => call["attempt"] || 1,
          "iteration" => idx + 1,
          "runtime_call_ordinal" => call["iteration"],
          "sample" => expectation["sample_eligible"] ? (call["block_target_sample"] || call["sample"]) : nil,
          "expected_argument" => call["expected_arg"],
          "expected_argument_serializable" => call["expected_arg_serializable"] == true,
          "expected_exception_message_pattern" => call["expected_exception_message_pattern"],
          "observed_invocation" => call["observed_invocation"],
          "verb" => call["verb"],
          "matcher_class" => call["matcher_class"],
          "target_serializable" => call["target_serializable"] == true,
              "observed_value" => call["target_serializable"] == true ? call["observed_target"] : nil,
              "observed_frozen" => call.key?("observed_frozen") ? call["observed_frozen"] : nil,
          "observed_path" => call.key?("observed_path") ? call["observed_path"] : nil,
              "observed_attributes" => call.key?("observed_attributes") ? call["observed_attributes"] : nil,
              "observed_exist" => call.key?("observed_exist") ? call["observed_exist"] : nil,
              "observed_class" => call.key?("observed_class") ? call["observed_class"] : nil,
              "observed_ancestors" => call.key?("observed_ancestors") ? call["observed_ancestors"] : nil,
              "observed_method_signatures" => call.key?("observed_method_signatures") ? call["observed_method_signatures"] : nil,
          "observed_respond_to_signature" => call.key?("observed_respond_to_signature") ? call["observed_respond_to_signature"] : nil,
              "observed_thrown" => call.key?("observed_thrown") ? call["observed_thrown"] : nil,
              "observed_yield_count" => call.key?("observed_yield_count") ? call["observed_yield_count"] : nil,
              "observed_yielded_args" => call.key?("observed_yielded_args") ? call["observed_yielded_args"] : nil,
              "observed_output" => call.key?("observed_output") ? call["observed_output"] : nil,
              "observed_error_class" => call.key?("observed_error_class") ? call["observed_error_class"] : nil,
              "observed_error_message" => call.key?("observed_error_message") ? call["observed_error_message"] : nil,
              "raised_exception_class" => call["raised_exception_class"],
              "raised_exception_message" => call["raised_exception_message"],
              "observed_change_before" => call.key?("observed_change_before") ? call["observed_change_before"] : nil,
              "observed_change_after" => call.key?("observed_change_after") ? call["observed_change_after"] : nil,
          "returned" => call["returned"],
          "aggregated_failure" => call["aggregated_failure"] == true,
          "outcome" => call["outcome"],
          "exception" => call["exception"]
        }
      end
    end

    def observed_from_calls(calls)
      call = calls.find { |c| c["target_serializable"] == true } || calls.first
      observed = call && call["target_serializable"] == true ? call["observed_target"] : nil
      exception = calls.map { |c| c["exception"] }.compact.first
      [observed, exception]
    end

    def observation_differs_from_expectation?(expectation, calls)
      return false if calls.empty? || expectation["extraction_status"] != "extracted"
      if expectation.dig("matcher", "framework") == "minitest_spec"
        return calls.any? { |call| call["outcome"] != "passed" }
      end

      matcher_name = expectation.dig("matcher", "name")
      if %w[eq be eql equal ==].include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          if matcher_name == "=="
            holds = call["target_serializable"] == true && observed == expectation["expected_value"]
            holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
            call["outcome"] != "passed" || !holds
          else
            call["outcome"] != "passed" ||
              !check_expectation_passed(expectation, observed, call["exception"])
          end
        end
      elsif %w[include assert_includes refute_includes].include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = include_expectation_holds?(observed, include_members_for(expectation), expectation.dig("matcher", "polarity"))
          call["outcome"] != "passed" || !holds
        end
      elsif CLASS_MATCHERS.include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = class_expectation_holds?(matcher_name, observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif PREFIX_MATCHERS.include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = prefix_expectation_holds?(matcher_name, observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif EMPTY_MATCHERS.include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = empty_expectation_holds?(observed)
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif MATCH_MATCHERS.include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = match_expectation_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif COLLECTION_MATCHERS.include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = contain_exactly_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "have_attributes"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = have_attributes_holds?(observed, expectation["expected_value"], call["observed_attributes"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "be_within"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = if expectation.dig("matcher", "modifier") == "percent_of"
                    percent_within_holds?(observed, expectation["expected_value"])
                  else
                    within_holds?(observed, expectation["expected_value"])
                  end
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif %w[be_truthy be_falsey be_falsy].include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = matcher_name == "be_truthy" ? ruby_truthy?(observed) : !ruby_truthy?(observed)
          holds = false unless call["target_serializable"] == true
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "be_nil"
        calls.any? do |call|
          holds = call["target_serializable"] == true && call["observed_target"].nil?
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif %w[and or].include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && matcher_constraint_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif %w[be_odd be_even be_positive be_negative be_zero].include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && integer_predicate_holds?(matcher_name, observed)
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "all"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && all_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "be_between"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && between_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "respond_to"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && respond_to_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "cover"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && cover_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "be_frozen"
        calls.any? do |call|
          holds = call["observed_frozen"] == true
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "have_key"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && have_key_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "have_value"
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && have_value_holds?(observed, expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "exist"
        calls.any? do |call|
          holds = call["observed_exist"] == true
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "throw_symbol"
        calls.any? do |call|
          holds = call["observed_thrown"] == expectation["expected_value"]
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "yield_control"
        calls.any? do |call|
          holds = yield_count_holds?(call["observed_yield_count"], expectation.dig("matcher", "modifier"), expectation["expected_value"])
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "raise_error"
        calls.any? do |call|
          observed_class = call["observed_error_class"]
          expected_class = expectation["expected_value"]
          ancestors = Array(call["observed_error_ancestors"])
          holds = observed_class.is_a?(String) &&
                  (expected_class.nil? || observed_class == expected_class.to_s || ancestors.include?(expected_class.to_s))
          if expectation["expected_message"]
            holds &&= raise_message_holds?(expectation["expected_message"], call["observed_error_message"])
          end
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif matcher_name == "change" && %w[by_at_least by_at_most to from].include?(expectation.dig("matcher", "modifier"))
        calls.any? do |call|
          before = call["observed_change_before"]
          after = call["observed_change_after"]
          expected = expectation["expected_value"]
          modifier = expectation.dig("matcher", "modifier")
          holds = before.is_a?(Numeric) && after.is_a?(Numeric) && (
            (modifier == "by_at_least" && expected.is_a?(Numeric) && (after - before) >= expected) ||
            (modifier == "by_at_most" && expected.is_a?(Numeric) && (after - before) <= expected) ||
            (modifier == "to" && after == expected && before != after) ||
            (modifier == "from" && before == expected && before != after)
          )
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif %w[yield_with_args yield_with_no_args].include?(matcher_name)
        calls.any? do |call|
          holds = call["observed_yielded_args"] == expectation["expected_value"]
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif %w[to_stdout to_stderr].include?(matcher_name)
        calls.any? do |call|
          holds = call["observed_output"] == expectation["expected_value"]
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      elsif ORDER_OPERATORS.include?(matcher_name)
        calls.any? do |call|
          observed = call["target_serializable"] == true ? call["observed_target"] : nil
          holds = call["target_serializable"] == true && comparison_holds?(observed, expectation["expected_value"], matcher_name)
          holds = !holds if expectation.dig("matcher", "polarity") == "not_to"
          call["outcome"] != "passed" || !holds
        end
      else
        calls.any? { |call| call["outcome"] != "passed" }
      end
    end

    TARGET_OBSERVER_SOURCE = <<~'RUBY'
      module IsolatedTargetCalls
        def sample_arg?(value)
          case value
          when nil, true, false, Integer, Symbol
            true
          when String
            value.encoding == Encoding::UTF_8 && value.valid_encoding?
          when Array
            value.all? { |item| sample_arg?(item) }
          when Data, Struct
            value.members.all? { |member| sample_arg?(value.public_send(member)) }
          else
            false
          end
        end

        def serialize_sample_value(value)
          case value
          when Struct
            serialized = []
            value.members.each do |member|
              ok, item_serialized = serialize_sample_value(value[member])
              return [false, nil] unless ok

              serialized << item_serialized
            end
            [true, serialized]
          when Array
            serialized = []
            value.each do |item|
              ok, item_serialized = serialize_sample_value(item)
              return [false, nil] unless ok

              serialized << item_serialized
            end
            [true, serialized]
          else
            serialize_value(value)
          end
        end

        def serialize_args(args, kwargs)
          ok_args, serialized_args = [], []
          args.each do |value|
            ok, serialized = serialize_sample_value(value)
            ok_args << ok
            serialized_args << serialized
          end
          ok_kwargs = true
          serialized_kwargs = {}
          kwargs.each do |key, value|
            ok, serialized = serialize_value(value)
            ok_kwargs &&= ok
            serialized_kwargs[key.to_s] = serialized
          end
          ok = ok_args.all? && ok_kwargs
          [ok, serialized_args, serialized_kwargs, ok && args.all? { |arg| sample_arg?(arg) }]
        rescue SystemStackError
          [false, [], {}, false]
        end

        def receiver_fields(klass, sym)
          return [] unless ENV["OBS_RECEIVER_STATE"] == "1"
          method = klass.method(sym)
          path, line = method.source_location
          return [] unless path && File.file?(path) && method.owner == klass.singleton_class

          require "prism"
          parsed = Prism.parse_file(path)
          return [] unless parsed.success?

          definitions = []
          parsed.value.breadth_first_search do |node|
            if node.is_a?(Prism::DefNode) && node.name == sym && node.location.start_line == line
              definitions << node
            end
            false
          end
          return [] unless definitions.one?

          fields = []
          definitions.first.breadth_first_search do |node|
            case node
            when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode,
                 Prism::InstanceVariableOperatorWriteNode, Prism::InstanceVariableOrWriteNode,
                 Prism::InstanceVariableAndWriteNode
              fields << node.name.to_s
            end
            false
          end
          fields.uniq.sort
        rescue LoadError, SystemCallError, NameError
          []
        end

        def receiver_snapshot(receiver, fields)
          return if fields.empty?

          fields.to_h do |name|
            return unless Object.instance_method(:instance_variable_defined?).bind_call(receiver, name)
            value = Object.instance_method(:instance_variable_get).bind_call(receiver, name)
            return unless Integer === value || TrueClass === value || FalseClass === value

            [name, value]
          end
        end

        def record_target_call(snapshot, returned, error, site, transition = nil, target_class: nil, target_method: nil)
          ok_args, serialized_args, serialized_kwargs, sample_types = snapshot
          ok_ret, serialized_ret = serialize_value(returned)
          current_target_calls << {
            "file" => site.absolute_path || site.path,
            "line" => site.lineno,
            "args" => serialized_args,
            "kwargs" => serialized_kwargs,
            "args_serializable" => ok_args,
            "sample_types" => sample_types,
            "returned" => serialized_ret,
            "returned_serializable" => ok_ret,
            "raised" => error,
            "target_class" => target_class,
            "target_method" => target_method
          }.tap { |call| call["transition"] = transition if transition }
        end

        def install_hook!(klass_name, method_name)
          return if klass_name.nil? || klass_name.empty? || method_name.nil? || method_name.empty?

          install_hooks!([{ "class" => klass_name, "method" => method_name }])
        end

        def install_hooks!(targets)
          @hooked ||= []
          Array(targets).each do |target|
            next unless target.is_a?(Hash)
            klass_name = target["class"]
            method_name = target["method"]
            next if klass_name.nil? || klass_name.empty? || method_name.nil? || method_name.empty?
            key = [klass_name.to_s, method_name.to_s]
            next if @hooked.include?(key)

            klass = Object.const_get(klass_name)
            sym = method_name.to_sym
            next unless klass.respond_to?(sym)

            observer = self
            fields = receiver_fields(klass, sym)
            wrapper = Module.new do
              define_method(sym) do |*args, **kwargs, &blk|
                site = caller_locations(1, 1).first
                args_before = observer.serialize_args(args, kwargs)
                before = observer.receiver_snapshot(self, fields)
                read = observer.leave_read(self, args) if sym == :pluck && observer.respond_to?(:leave_read)
                begin
                  ret = kwargs.empty? ? super(*args, &blk) : super(*args, **kwargs, &blk)
                  unless fields.empty?
                    transition = { "before" => before, "after" => observer.receiver_snapshot(self, fields) }
                  end
                  observer.record_target_call(args_before, ret, nil, site, transition, target_class: klass_name, target_method: sym.to_s)
                  observer.current_target_calls.last["leave_read"] = read if read
                  ret
                rescue Exception => e
                  observer.record_target_call(args_before, nil, "#{e.class}: #{e.message.lines.first.to_s.strip}", site,
                                              target_class: klass_name, target_method: sym.to_s)
                  raise
                end
              end
            end
            klass.singleton_class.prepend(wrapper)
            @hooked << key
          rescue NameError
            next
          end
        end

        def current_target_calls
          Thread.current[:isolated_target_calls] ||= []
        end

        def reset_target_calls
          Thread.current[:isolated_target_calls] = []
          Thread.current[:isolated_target_cursor] = 0
        end

        def take_sample(site, expected, actual)
          cursor = Thread.current[:isolated_target_cursor] || 0
          Thread.current[:isolated_target_cursor] = current_target_calls.size
          return unless site && current_target_calls.size == cursor + 1
          call = current_target_calls.last
          return unless same_file?(site.absolute_path || site.path, call["file"]) && site.lineno == call["line"]
          return unless call["args_serializable"] && call["kwargs"].empty?
          return unless call["sample_types"]
          return unless call["raised"].nil? && call["returned_serializable"]
          ok_actual, serialized_actual = serialize_value(actual)
          return unless ok_actual && call["returned"].eql?(serialized_actual)
          ok_expected, serialized_expected = serialize_value(expected)
          return unless ok_expected

          sample = { "args" => call["args"], "expected" => serialized_expected }
          sample["transition"] = call["transition"] if call["transition"]
          sample
        end
      end
    RUBY

    RSPEC_OBSERVER_SOURCE = TARGET_OBSERVER_SOURCE + <<~'RUBY'
      # frozen_string_literal: true
      require "json"
      require "digest"
      require "rbconfig"

      module IsolatedExpectationObserver
        extend IsolatedTargetCalls
        @records = []
        @mutex = Mutex.new
        @normalized_paths = {}

        class << self
          attr_reader :records

          def observe_leave_requests(targets, example)
            enabled = targets.any? do |target|
              target["method"] == "pluck" && %w[LeaveRequestRecord LeaveAuditRecord].include?(target["class"])
            end
            return example.run unless enabled && defined?(ActiveSupport::Notifications)

            thread = Thread.current
            thread[:rf166_leave_requests] = []
            record = lambda do |*args|
              next unless Thread.current == thread

              payload = args.last
              params = payload[:params]
              thread[:rf166_leave_requests] << {
                "method" => payload[:method], "path" => payload[:path], "status" => payload[:status],
                "params" => params.slice("employee_id", "requested_days", "idempotency_key").to_h,
                "after_expectations" => current_calls.size
              }
            end
            ActiveSupport::Notifications.subscribed(record, "process_action.action_controller") { example.run }
          end

          def leave_read(model, args)
            requests = Thread.current[:rf166_leave_requests]
            return unless requests && !requests.empty? && defined?(ActiveRecord::Base) && model < ActiveRecord::Base

            sql = case [model.name, args]
                  when ["LeaveRequestRecord", %i[id employee_id request_key requested_days]]
                    "SELECT id, employee_id, request_key, requested_days, approved_by_id FROM leave_requests ORDER BY id"
                  when ["LeaveAuditRecord", %i[request_id event]]
                    "SELECT id, request_id, event, actor_id, employee_id FROM leave_audit_logs ORDER BY id"
                  else return
                  end
            rows = model.uncached { model.connection_pool.with_connection { |conn| conn.select_all(sql).to_a } }
            { "rows" => rows, "request_index" => requests.length - 1,
              "request" => requests.last, "expectation_ordinal" => current_calls.size + 1 }
          end

          def reset!
            Thread.current[:isolated_expect_calls] = []
            reset_target_calls
          end

          def current_calls
            Thread.current[:isolated_expect_calls] ||= []
          end

          def same_file?(candidate, target)
            return false if candidate.nil? || target.nil?
            return true if candidate == target

            normalize(candidate) == normalize(target)
          end

          def normalize(path)
            key = path.to_s
            return @normalized_paths[key] if @normalized_paths.key?(key)

            expanded = File.exist?(key) ? File.realpath(key) : File.expand_path(key)
            @normalized_paths[key] = Gem.win_platform? ? expanded.tr("\\", "/").downcase : expanded
          end

          def serialize_value(value)
            case value
            when nil, true, false, Integer, Float
              [true, value]
            when String
              return [false, nil] unless value.encoding == Encoding::UTF_8 && value.valid_encoding?

              [true, String.new(value)]
            when Symbol
              [true, { "type" => "symbol", "name" => value.to_s }]
            when Array
              serialized = []
              value.each do |item|
                ok, item_serialized = serialize_nested_value(item)
                return [false, nil] unless ok

                serialized << item_serialized
              end
              [true, serialized]
            when Hash
              entries = []
              value.each do |key, item|
                return [false, nil] unless key.is_a?(String) || key.is_a?(Symbol)

                ok, item_serialized = serialize_nested_value(item)
                return [false, nil] unless ok

                encoded_key = key.is_a?(Symbol) ? { "type" => "symbol", "name" => key.to_s } : key
                entries << { "key" => encoded_key, "value" => item_serialized }
              end
              [true, { "type" => "hash", "entries" => entries }]
            when Data
              serialized = []
              value.members.each do |member|
                ok, item_serialized = serialize_nested_value(value.public_send(member))
                return [false, nil] unless ok

                serialized << item_serialized
              end
              [true, serialized]
            when Struct
              entries = []
              value.members.each do |member|
                ok, item_serialized = serialize_nested_value(value[member])
                return [false, nil] unless ok

                entries << { "key" => { "type" => "symbol", "name" => member.to_s }, "value" => item_serialized }
              end
              entries.empty? ? [false, nil] : [true, { "type" => "hash", "entries" => entries }]
            when Module
              value.name ? [true, value.name] : [false, nil]
            when Range
              return [false, nil] unless value.begin.is_a?(Integer) && value.end.is_a?(Integer)

              [true, { "type" => "range", "begin" => value.begin, "end" => value.end, "exclusive" => value.exclude_end? }]
            when Regexp
              [true, value.inspect]
            else
              [false, nil]
            end
          end

          def serialize_nested_value(value)
            return [true, { "type" => "symbol", "name" => value.to_s }] if value.is_a?(Symbol)

            serialize_value(value)
          end

          def start_expectation(verb, matcher, target, locations)
            site = locations.find { |loc| same_file?(loc.absolute_path || loc.path, ENV["OBS_SPEC_PATH"]) } || locations.first
            ok, serialized = serialize_value(target)
            observed_path = begin
              path = target.to_path if target.respond_to?(:to_path)
              String.new(path) if path.is_a?(String) && path.encoding == Encoding::UTF_8 && path.valid_encoding?
            rescue StandardError
              nil
            end
            expected = matcher.expected if %w[RSpec::Matchers::BuiltIn::Eq RSpec::Matchers::BuiltIn::Eql].include?(matcher.class.name)
            comparison = matcher.class.name == "RSpec::Matchers::BuiltIn::BeComparedTo"
            expected = matcher.expected if comparison
            sample = take_sample(site, expected, target)
            sample["operator"] = matcher.instance_variable_get(:@operator).to_s if sample && comparison
            observed_method_signatures = if matcher.class.name == "RSpec::Matchers::BuiltIn::RespondTo"
                                           Array(matcher.instance_variable_get(:@names)).map do |name|
                                             responds = target.respond_to?(name)
                                             parameters = if responds
                                                            begin
                                                              target.method(name).parameters.map { |kind, parameter| [kind.to_s, parameter&.to_s] }
                                                            rescue NameError
                                                              nil
                                                            end
                                                          end
                                             { "name" => name.to_s, "responds" => responds, "parameters" => parameters }
                                           end
                                         end
            observed_respond_to_signature = if matcher.class.name == "RSpec::Matchers::BuiltIn::RespondTo"
                                              arity = matcher.instance_variable_get(:@expected_arity)
                                              encoded_arity = if arity.is_a?(Range)
                                                                { "begin" => arity.begin, "end" => arity.end, "exclusive" => arity.exclude_end? }
                                                              else
                                                                arity
                                                              end
                                              {
                                                "names" => Array(matcher.instance_variable_get(:@names)).map(&:to_s),
                                                "arity" => encoded_arity,
                                                "keywords" => Array(matcher.instance_variable_get(:@expected_keywords)).map(&:to_s),
                                                "arbitrary_keywords" => matcher.instance_variable_get(:@arbitrary_keywords) == true,
                                                "unlimited_arguments" => matcher.instance_variable_get(:@unlimited_arguments) == true
                                              }
                                            end
            observed_attributes = nil
            if matcher.class.name == "RSpec::Matchers::BuiltIn::HaveAttributes" && matcher.expected.is_a?(Hash)
              entries = []
              matcher.expected.each do |key, _value|
                next unless target.respond_to?(key)

                attr_ok, attr_serialized = serialize_nested_value(target.public_send(key))
                next unless attr_ok

                entries << { "key" => { "type" => "symbol", "name" => key.to_s }, "value" => attr_serialized }
              end
              observed_attributes = { "type" => "hash", "entries" => entries } unless entries.empty?
            end
            record = {
              "call_site" => {
                "file" => site ? File.expand_path(site.absolute_path || site.path) : nil,
                "line" => site ? site.lineno : nil
              },
              "verb" => verb.to_s,
              "sample" => sample,
              "matcher_class" => matcher ? matcher.class.name.to_s : nil,
              "target_serializable" => ok,
              "observed_target" => serialized,
              "observed_method_signatures" => observed_method_signatures,
              "observed_respond_to_signature" => observed_respond_to_signature,
              "observed_path" => observed_path,
              "observed_frozen" => target.frozen?,
              "observed_attributes" => observed_attributes,
              "observed_exist" => (target.exist? if target.respond_to?(:exist?)),
              "observed_class" => (target.class.name if target.class.name.is_a?(String) && !target.class.name.empty?),
              "observed_ancestors" => target.class.ancestors.filter_map { |mod| mod.name if mod.name.is_a?(String) && !mod.name.empty? },
              "outcome" => nil,
              "exception" => nil,
              "returned" => nil,
              "aggregated_failure" => false,
              "attempt" => 1,
              "iteration" => nil
            }
            if (Thread.current[:rf166_generated_example] || Thread.current[:rf166_leave_requests]) && matcher.class.name == "RSpec::Matchers::BuiltIn::Eq"
              record["expected_arg_serializable"], record["expected_arg"] = serialize_value(matcher.expected)
            end
            current_calls << record
            record["iteration"] = current_calls.length
            record
          end

          def finish_expectation(record, outcome, error, returned)
            ok_ret, serialized_ret = serialize_value(returned)
            record["outcome"] = outcome
            record["exception"] = error
            record["returned_serializable"] = ok_ret
            record["returned"] = serialized_ret
          end

          def observe_expectation(verb, matcher, target, locations)
            record = nil
            outcome = "passed"
            error = nil
            returned = nil
            failure_notifier = RSpec::Support.failure_notifier
            aggregated_failures_before = if failure_notifier.respond_to?(:failures)
                                           failure_notifier.failures.length
                                         end
            begin
              record = start_expectation(verb, matcher, target, locations)
              returned = yield
              aggregated_failure = failure_notifier.respond_to?(:failures) &&
                                   failure_notifier.failures.length > aggregated_failures_before
              if returned == false || aggregated_failure
                outcome = "failed"
                record["aggregated_failure"] = aggregated_failure == true
              else
                outcome = "passed"
              end
              returned
            rescue RSpec::Expectations::ExpectationNotMetError => e
              outcome = "failed"
              error = "#{e.class}: #{e.message.lines.first.to_s.strip}"
              raise
            rescue Exception => e
              outcome = "error"
              error = "#{e.class}: #{e.message.lines.first.to_s.strip}"
              raise
            ensure
              if record && matcher.class.name == "RSpec::Matchers::BuiltIn::ThrowSymbol"
                caught = matcher.instance_variable_defined?(:@caught_symbol) ? matcher.instance_variable_get(:@caught_symbol) : nil
                ok, serialized = serialize_value(caught)
                record["observed_thrown"] = ok ? serialized : nil
              end
              if record && matcher.class.name == "RSpec::Matchers::BuiltIn::YieldControl"
                probe = matcher.instance_variable_defined?(:@probe) ? matcher.instance_variable_get(:@probe) : nil
                record["observed_yield_count"] = probe.respond_to?(:num_yields) ? probe.num_yields : nil
              end
              if record && matcher.class.name == "RSpec::Matchers::BuiltIn::YieldWithArgs"
                ok, serialized = serialize_value(matcher.actual)
                record["observed_yielded_args"] = ok ? serialized : nil
              end
              if record && matcher.class.name == "RSpec::Matchers::BuiltIn::YieldWithNoArgs"
                probe = matcher.instance_variable_defined?(:@probe) ? matcher.instance_variable_get(:@probe) : nil
                yielded = probe.respond_to?(:yielded_args) ? probe.yielded_args : nil
                observed = if yielded == [[]]
                  []
                elsif yielded.is_a?(Array) && yielded.length == 1
                  yielded.first
                else
                  yielded
                end
                ok, serialized = serialize_value(observed)
                record["observed_yielded_args"] = ok ? serialized : nil
              end
              if record && matcher.class.name == "RSpec::Matchers::BuiltIn::Output"
                ok, serialized = serialize_value(matcher.actual)
                record["observed_output"] = ok ? serialized : nil
              end
              if record && matcher.class.name == "RSpec::Matchers::BuiltIn::RaiseError"
                err = matcher.instance_variable_defined?(:@actual_error) ? matcher.instance_variable_get(:@actual_error) : nil
                record["observed_error_class"] = err.respond_to?(:class) && err ? err.class.name : nil
                record["observed_error_ancestors"] = err.respond_to?(:class) && err ? err.class.ancestors.filter_map { |ancestor| ancestor.name unless ancestor == Object } : nil
                record["observed_error_message"] = err.respond_to?(:message) && err ? err.message : nil
              end
              if record && %w[RSpec::Matchers::BuiltIn::Change RSpec::Matchers::BuiltIn::ChangeRelatively RSpec::Matchers::BuiltIn::ChangeToValue RSpec::Matchers::BuiltIn::ChangeFromValue].include?(matcher.class.name)
                details = matcher.instance_variable_defined?(:@change_details) ? matcher.instance_variable_get(:@change_details) : nil
                before = details&.instance_variable_get(:@actual_before)
                after = details&.instance_variable_get(:@actual_after)
                before_ok, before_val = serialize_value(before)
                after_ok, after_val = serialize_value(after)
                record["observed_change_before"] = before_ok ? before_val : nil
                record["observed_change_after"] = after_ok ? after_val : nil
              end
              finish_expectation(record, outcome, error, returned) if record
            end
          end

          def append_example(record)
            @mutex.synchronize { @records << record }
          end
        end
      end

      module RSpecExpectationProbe
        def to(matcher = nil, message = nil, &block)
          IsolatedExpectationObserver.observe_expectation(:to, matcher, target, caller_locations(1, 40)) { super }
        end

        def not_to(matcher = nil, message = nil, &block)
          IsolatedExpectationObserver.observe_expectation(:not_to, matcher, target, caller_locations(1, 40)) { super }
        end

        def to_not(matcher = nil, message = nil, &block)
          IsolatedExpectationObserver.observe_expectation(:to_not, matcher, target, caller_locations(1, 40)) { super }
        end
      end
      RSpec::Expectations::ExpectationTarget::InstanceMethods.prepend(RSpecExpectationProbe)

      RSpec.configure do |config|
        config.around(:each) do |example|
          targets = JSON.parse(ENV.fetch("OBS_TARGETS_JSON", "[]")) rescue []
          targets = [{ "class" => ENV["OBS_TARGET_CLASS"], "method" => ENV["OBS_TARGET_METHOD"] }] if targets.empty?
          IsolatedExpectationObserver.install_hooks!(targets)
          IsolatedExpectationObserver.reset!
          Thread.current[:rf166_generated_example] = example.example_group.examples.count do |peer|
            peer.metadata[:location] == example.metadata[:location]
          end > 1
          begin
            IsolatedExpectationObserver.observe_leave_requests(targets, example)
          ensure
            Thread.current[:rf166_generated_example] = nil
            requests = Thread.current[:rf166_leave_requests]
            Thread.current[:rf166_leave_requests] = nil
            res = example.execution_result
            IsolatedExpectationObserver.append_example({
              "id" => example.id,
              "description" => example.description,
              "full_description" => example.full_description,
              "file_path" => example.metadata[:file_path],
              "line_number" => example.metadata[:line_number],
              "status" => res.status.to_s,
              "pending_message" => res.pending_message,
              "skipped_declared" => example.metadata[:skip] == true,
              "exception_class" => res.exception ? res.exception.class.name.to_s : nil,
              "exception" => res.exception ? "#{res.exception.class}: #{res.exception.message.lines.first.to_s.strip}" : nil,
              "calls" => IsolatedExpectationObserver.current_target_calls.dup,
              "leave_requests" => requests,
              "expectation_count" => IsolatedExpectationObserver.current_calls.length,
              "expectation_calls" => IsolatedExpectationObserver.current_calls.dup,
              "observation_complete" => true
            })
          end
        end

        config.after(:suite) do
          File.write(ENV.fetch("OBS_OUTPUT_PATH"), JSON.pretty_generate({
            "observer_complete" => true,
            "runtime_environment" => {
              "ruby_engine" => RUBY_ENGINE,
              "ruby_version" => RUBY_VERSION,
              "ruby_patchlevel" => RUBY_PATCHLEVEL,
              "ruby_description" => RUBY_DESCRIPTION,
              "ruby_executable_sha256" => Digest::SHA256.file(RbConfig.ruby).hexdigest,
              "rspec_version" => RSpec::Core::Version::STRING
            },
            "examples" => IsolatedExpectationObserver.records
          }))
        end
      end
    RUBY

    def extract_static(spec_path:, revision:, input_types_and_units: {})
      source = File.binread(spec_path).force_encoding("utf-8")
      source_digest = Digest::SHA256.hexdigest(source)
      parsed = Prism.parse(source)
      unless parsed.errors.empty?
        return {
          "parse_ok" => false,
          "parse_errors" => parsed.errors.map(&:message),
          "source_digest" => source_digest,
          "examples" => []
        }
      end

      visitor = StaticSpecVisitor.new(spec_path, source_digest, revision, input_types_and_units)
      parsed.value.accept(visitor)
      {
        "parse_ok" => true,
        "source_digest" => source_digest,
        "examples" => visitor.examples
      }
    end

    def generated_observations_complete?(results, observations)
      return false unless (results + observations).all? do |row|
        row.is_a?(Hash) && row["line_number"].is_a?(Integer) && row["line_number"].positive? &&
          row["file_path"].is_a?(String) && !row["file_path"].empty?
      end

      ids = results.map { |row| row["id"] }
      return false unless ids.size > 1 && ids.uniq.size == ids.size && ids.all? { |id| id.is_a?(String) && !id.empty? }
      return false unless observations.size == ids.size

      by_id = observations.to_h { |row| [row["id"], row] }
      results.all? do |row|
        obs = by_id[row["id"]]
        next false unless obs && obs["observation_complete"] == true &&
                          obs["line_number"] == row["line_number"] && obs["file_path"] == row["file_path"]

        calls = obs["expectation_calls"]
        calls.is_a?(Array) && calls.size == obs["expectation_count"] &&
          calls.each_with_index.all? do |call, i|
            next false unless call.is_a?(Hash) && call["iteration"] == i + 1 && %w[passed failed error].include?(call["outcome"])

            site = call["call_site"]
            site.is_a?(Hash) && site["file"].is_a?(String) && !site["file"].empty? &&
              site["line"].is_a?(Integer) && site["line"].positive? &&
              %w[to not_to to_not].include?(call["verb"]) &&
              call["matcher_class"].is_a?(String) && !call["matcher_class"].empty?
          end
      end
    end

    def observe_isolated_rspec(spec_path:, target_class:, target_method:, target_targets: nil, repo_root:, receiver_state: false)
      ruby34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby
      rails_dir = File.join(repo_root, "rails_example")
      gemfile = File.join(rails_dir, "Gemfile")
      abs_spec = File.expand_path(spec_path)
      runtime_environment_before = rspec_runtime_environment_binding(
        ruby_executable: ruby34, gemfile: gemfile
      )
      timed_out = false

      Dir.mktmpdir("rspec-expect-obs") do |dir|
        obs_out = File.join(dir, "runtime_obs.json")
        rspec_out = File.join(dir, "rspec_results.json")
        obs_rb = File.join(dir, "observer.rb")
        File.write(obs_rb, RSPEC_OBSERVER_SOURCE, encoding: "utf-8")

        env = {
          "BUNDLE_GEMFILE" => File.join(rails_dir, "Gemfile"),
          "OBS_TARGET_CLASS" => target_class.to_s,
          "OBS_RECEIVER_STATE" => receiver_state ? "1" : "0",
          "OBS_TARGET_METHOD" => target_method.to_s,
          "OBS_TARGETS_JSON" => JSON.generate(target_targets || []),
          "OBS_SPEC_PATH" => abs_spec,
          "OBS_OUTPUT_PATH" => obs_out
        }
        cmd = [ruby34, "-rbundler/setup", "-S", "rspec", "--format", "json", "--out", rspec_out, "-r", obs_rb, abs_spec]
        _stdout, stderr, status, timed_out = capture_runtime(env, *cmd, chdir: rails_dir)
        rspec_json = File.file?(rspec_out) ? JSON.parse(File.read(rspec_out, encoding: "utf-8")) : nil
        obs_text = File.file?(obs_out) ? File.read(obs_out, encoding: "utf-8") : nil
        obs_json = obs_text ? JSON.parse(obs_text) : nil
        trace_payload = obs_json ? sanitize_runtime_trace(obs_json) : nil
        trace_digest = trace_payload ? Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload)) : nil
        observer_complete = !timed_out && !obs_json.nil? && obs_json["observer_complete"] == true
        child_environment = trace_payload.is_a?(Hash) ? trace_payload["runtime_environment"] : nil
        runtime_environment = rspec_runtime_environment_binding(ruby_executable: ruby34, gemfile: gemfile)
        runtime_environment["rspec_version"] = child_environment["rspec_version"] if child_environment.is_a?(Hash)
        runtime_environment_changed_fields = runtime_environment_before.keys.select do |key|
          runtime_environment_before[key] != runtime_environment[key]
        end
        child_ruby_environment_matches = child_environment.is_a?(Hash) &&
          %w[ruby_engine ruby_version ruby_patchlevel ruby_description ruby_executable_sha256].all? do |key|
            child_environment[key] == runtime_environment[key]
          end
        locked_rspec_version_matches = runtime_environment["locked_rspec_core_version"].is_a?(String) &&
          runtime_environment["rspec_version"] == runtime_environment["locked_rspec_core_version"]
        runtime_environment_status = if runtime_environment_changed_fields.any?
                                       "changed_during_observation"
                                     elsif !child_ruby_environment_matches || !runtime_environment.key?("rspec_version") || !locked_rspec_version_matches
                                       "runtime_environment_mismatch"
                                     else
                                       "unchanged"
                                     end

        obs_examples = obs_json ? Array(obs_json["examples"]) : []
        unless obs_examples.all? { |row| row.is_a?(Hash) }
          observer_complete = false
          obs_examples = []
        end
        obs_by_id = obs_examples.to_h { |e| [e["id"], e] }
        obs_by_line = obs_examples.group_by { |e| e["line_number"] }

        # Merge authoritative RSpec JSON statuses (`passed`/`failed`/`pending`)
        # with our observer's per-example expectation and target-call traces.
        merged_examples =
          if rspec_json && rspec_json["examples"].is_a?(Array)
            results = rspec_json["examples"]
            result_ids = results.map { |row| row["id"] }
            complete_ids = result_ids.uniq.size == results.size && obs_by_id.size == obs_examples.size &&
                           results.size == rspec_json.dig("summary", "example_count") &&
                           result_ids.size == obs_examples.size && result_ids.all? { |id| obs_by_id.key?(id) }
            generated = results.group_by { |row| row["line_number"] }.filter_map do |line, rows|
              observed = obs_by_line.fetch(line, [])
              next if rows.size == 1 && observed.size <= 1

              [line, complete_ids && generated_observations_complete?(rows, observed)]
            end.to_h
            results.map do |re|
              ln = re["line_number"]
              obs_ex = if generated.key?(ln)
                         generated[ln] ? obs_by_id.fetch(re["id"]) : {}
                       else
                         obs_by_id[re["id"]] || (obs_by_line[ln] || []).first || {}
                       end
              {
                "id" => runtime_trace_example_id(re["id"]),
                "description" => re["description"],
                "full_description" => re["full_description"],
                "file_path" => re["file_path"],
                "line_number" => ln,
                "status" => re["status"].to_s,
                "pending_message" => re["pending_message"],
                "skipped_declared" => obs_ex["skipped_declared"] == true,
                "exception_class" => obs_ex["exception_class"] || re.dig("exception", "class"),
                "exception" => re.dig("exception", "message"),
                "calls" => Array(obs_ex["calls"]),
                "expectation_calls" => Array(obs_ex["expectation_calls"]),
                "observation_complete" => !timed_out && obs_ex["observation_complete"] == true && %w[passed failed pending].include?(re["status"].to_s)
              }
            end
          else
            obs_examples
          end

        {
          "command" => "bundle exec rspec --format json -r <observer> #{File.basename(abs_spec)}",
          "exit_code" => status&.exitstatus,
          "timed_out" => timed_out,
          "rspec_summary" => rspec_json ? rspec_json["summary"] : nil,
          "stderr_first_line" => stderr.lines.first.to_s.strip,
          "observer_complete" => observer_complete,
          "rspec_json_present" => !rspec_json.nil?,
          "trace_digest" => trace_digest,
          "trace_payload" => trace_payload,
          "runtime_environment" => runtime_environment,
          "runtime_environment_status" => runtime_environment_status,
          "runtime_environment_changed_fields" => runtime_environment_changed_fields,
          "examples" => merged_examples
        }
      end
    end

    def extract_and_observe(spec_path:, target_class:, target_method:, input_types_and_units: {}, repo_root: File.expand_path("../..", __dir__))
      extractor_digest = extractor_source_digest
      revision = current_revision(repo_root)
      static = extract_static(spec_path: spec_path, revision: revision, input_types_and_units: input_types_and_units)
      runtime = observe_isolated_rspec(spec_path: spec_path, target_class: target_class, target_method: target_method, repo_root: repo_root)
      source_unchanged, source_digest_after = source_digest_after_observation(spec_path, static["source_digest"])

      runtime_by_line = runtime.fetch("examples").group_by { |e| e["line_number"] }
      expectations = []

      static.fetch("examples").each do |ex|
        candidates = runtime_by_line[ex["line"]] || []
        rt = candidates.length == 1 ? candidates.first : nil
        complete = runtime["observer_complete"] == true && !rt.nil? && rt["observation_complete"] == true
        rt_status =
          if ex["static_skipped"] || (rt && rt["skipped_declared"] == true)
            "skipped"
          elsif rt && %w[passed failed pending].include?(rt["status"].to_s)
            rt["status"]
          else
            "unknown"
          end
        rt_calls = rt ? Array(rt["calls"]) : []
        exec_calls = rt ? Array(rt["expectation_calls"]) : []
        static_expects = ex.fetch("expects")
        mapping, unmatched_runtime_calls = map_expectations_to_runtime(static_expects, exec_calls, complete)
        extra_target_calls = !rt.nil? && rt_calls.length > exec_calls.length

        static_expects.each_with_index do |exp, idx|
          match = mapping[idx] || { "calls" => [], "status" => "unknown" }
          matched = match["status"] == "matched" && !match["calls"].empty?
          ambiguous = match["status"] == "ambiguous" || (extra_target_calls && matched)
          calls = matched && !ambiguous ? match["calls"] : []

          ext_status =
            if exp["extraction_status"] != "extracted"
              exp["extraction_status"]
            elsif ambiguous
              "ambiguous_correspondence"
            else
              "extracted"
            end

          exec_status =
            if rt_status == "pending"
              "pending"
            elsif rt_status == "skipped"
              "skipped"
            elsif ambiguous
              "unknown"
            elsif matched
              outcomes = calls.map { |c| c["outcome"] }
              if outcomes.include?("failed")
                "failed"
              elsif outcomes.include?("error")
                "error"
              else
                "passed"
              end
            elsif match["status"] == "not_reached" && complete
              "not_reached"
            else
              "unknown"
            end

          hypothesis_only = %w[pending skipped not_reached unknown].include?(exec_status)
          observed_val, raised_err = matched && !ambiguous ? observed_from_calls(calls) : [nil, nil]
          diff_flag = matched && !ambiguous && observation_differs_from_expectation?(exp, calls)
          evidence = matched && !ambiguous ? build_runtime_evidence(exp, calls, {
            runtime_example_id: (rt && (rt["id"] || "line#{ex['line']}")) || "unknown",
            example_id: ex["example_id"],
            revision: revision,
            source_digest: static["source_digest"],
            trace_digest: runtime["trace_digest"]
          }) : []

          unsupported_reason = exp["unsupported_reason"]
          if ext_status == "ambiguous_correspondence"
            unsupported_reason = "runtime expectation/operation calls could not be paired uniquely for #{static_expects.length} static expects in example (target calls=#{rt_calls.length}, expectation calls=#{exec_calls.length})"
          elsif exec_status == "not_reached" && unsupported_reason.nil?
            unsupported_reason = "not_reached: no runtime expectation execution was observed in the complete example trace (conditional branch not taken or example terminated before this expectation)"
          elsif exec_status == "unknown" && unsupported_reason.nil?
            unsupported_reason = if runtime["timed_out"]
                                   "runtime observation timed out"
                                 else
                                   rt.nil? ? "missing runtime example observation log" : "runtime observation incomplete or expectation correspondence ambiguous"
                                 end
          elsif hypothesis_only && unsupported_reason.nil?
            unsupported_reason = rt&.dig("pending_message") || "example was #{exec_status} and not executed as active verification"
          end

          expectations << {
            "example_id" => ex["example_id"],
            "runtime_example_id" => rt && rt["id"],
            "example_description" => ex["description"],
            "expectation_id" => exp["expectation_id"],
            "revision" => revision,
            "source_location" => exp["source_location"],
            "source_digest" => static["source_digest"],
            "runtime_trace_digest" => runtime["trace_digest"],
            "setup" => ex["setup"],
            "input_types_and_units" => input_types_and_units,
            "operation" => exp["operation"],
            "matcher" => exp["matcher"],
            "expected_value" => exp["expected_value"],
            "expected_message" => exp["expected_message"],
            "expected_members" => exp["expected_members"],
            "observed_value" => observed_val,
            "observed_method_signatures" => matched && !ambiguous ? RSpecExpectationExtractor.observed_method_signatures_from_calls(calls) : nil,
            "observed_frozen" => matched && !ambiguous ? RSpecExpectationExtractor.observed_frozen_from_calls(calls) : nil,
            "observed_attributes" => matched && !ambiguous ? RSpecExpectationExtractor.observed_attributes_from_calls(calls) : nil,
            "observed_exist" => matched && !ambiguous ? RSpecExpectationExtractor.observed_exist_from_calls(calls) : nil,
            "observed_class" => matched && !ambiguous ? RSpecExpectationExtractor.observed_class_from_calls(calls) : nil,
            "observed_ancestors" => matched && !ambiguous ? RSpecExpectationExtractor.observed_ancestors_from_calls(calls) : nil,
            "observed_thrown" => matched && !ambiguous ? RSpecExpectationExtractor.observed_thrown_from_calls(calls) : nil,
            "observed_yield_count" => matched && !ambiguous ? RSpecExpectationExtractor.observed_yield_count_from_calls(calls) : nil,
            "observed_yielded_args" => matched && !ambiguous ? RSpecExpectationExtractor.observed_yielded_args_from_calls(calls) : nil,
            "observed_output" => matched && !ambiguous ? RSpecExpectationExtractor.observed_output_from_calls(calls) : nil,
            "observed_error_class" => matched && !ambiguous ? RSpecExpectationExtractor.observed_error_class_from_calls(calls) : nil,
            "observed_error_ancestors" => matched && !ambiguous ? calls.find { |call| call.key?("observed_error_ancestors") }&.fetch("observed_error_ancestors") : nil,
            "observed_error_message" => matched && !ambiguous ? RSpecExpectationExtractor.observed_error_message_from_calls(calls) : nil,
            "observed_change_before" => matched && !ambiguous ? RSpecExpectationExtractor.observed_change_before_from_calls(calls) : nil,
            "observed_change_after" => matched && !ambiguous ? RSpecExpectationExtractor.observed_change_after_from_calls(calls) : nil,
            "observed_exception" => raised_err,
            "observation_status" => matched && !ambiguous ? "observed" : (exec_status == "unknown" ? "unknown" : "not_observed"),
            "runtime_match_status" => ambiguous ? "ambiguous" : match["status"],
            "runtime_evidence" => evidence,
            "unmatched_runtime_expectation_calls" => unmatched_runtime_calls,
            "observation_differs_from_expectation" => diff_flag,
            "state_and_side_effects" => { "pure_call_assumed" => true, "db_changes_observed" => "not_monitored_in_pr1" },
            "preconditions" => ex["preconditions"],
            "stubs_and_mocks" => ex["stubs_and_mocks"],
            "extraction_status" => ext_status,
            "execution_status" => exec_status,
            "hypothesis_only" => hypothesis_only,
            "unsupported_reason" => unsupported_reason
          }
        end
      end

      spec_status =
        if !source_unchanged
          "unknown"
        elsif static.fetch("examples").empty?
          "zero_examples"
        elsif expectations.any? { |e| %w[failed error].include?(e["execution_status"]) }
          "has_failures"
        elsif expectations.all? { |e| e["execution_status"] == "pending" || e["execution_status"] == "skipped" }
          "all_pending_or_skipped"
        elsif expectations.any? { |e| e["execution_status"] == "passed" } || runtime["exit_code"]&.zero?
          "executed"
        else
          "unknown"
        end

      invalidate_changed_source_observations!(expectations) unless source_unchanged
      counts = {
        "total_examples" => static.fetch("examples").length,
        "total_expectations" => expectations.length,
        "static_candidates" => expectations.length,
        "runtime_confirmed" => expectations.count { |e| Array(e["runtime_evidence"]).any? },
        "success" => expectations.count { |e| e["execution_status"] == "passed" && e["extraction_status"] == "extracted" && !e["hypothesis_only"] },
        "extracted" => expectations.count { |e| e["extraction_status"] == "extracted" },
        "unsupported_matcher" => expectations.count { |e| e["extraction_status"] == "unsupported_matcher" },
        "ambiguous_correspondence" => expectations.count { |e| e["extraction_status"] == "ambiguous_correspondence" },
        "passed" => expectations.count { |e| e["execution_status"] == "passed" },
        "failed" => expectations.count { |e| e["execution_status"] == "failed" },
        "error" => expectations.count { |e| e["execution_status"] == "error" },
        "pending" => expectations.count { |e| e["execution_status"] == "pending" },
        "skipped" => expectations.count { |e| e["execution_status"] == "skipped" },
        "not_reached" => expectations.count { |e| e["execution_status"] == "not_reached" },
        "unknown" => expectations.count { |e| e["execution_status"] == "unknown" }
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "framework" => "rspec",
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "extracted_at" => Time.now.utc.iso8601,
        "revision" => revision,
        "extractor_sha256" => extractor_digest,
        "spec_path" => source_reference(spec_path),
        "source_digest" => static["source_digest"],
        "source_digest_after_runtime" => source_digest_after,
        "observation_status" => source_unchanged ? "source_unchanged" : "source_changed_during_observation",
        "target" => { "class" => target_class, "method" => target_method },
        "spec_execution_status" => spec_status,
        "counts" => counts,
        "runtime_probe" => {
          "command" => runtime["command"],
          "exit_code" => runtime["exit_code"],
          "timed_out" => runtime["timed_out"] == true,
          "rspec_summary" => runtime["rspec_summary"],
          "observer_complete" => runtime["observer_complete"],
          "trace_digest" => runtime["trace_digest"],
          "trace_payload" => runtime["trace_payload"],
          "runtime_environment" => runtime["runtime_environment"],
          "runtime_environment_status" => runtime["runtime_environment_status"],
          "stderr_first_line" => runtime["stderr_first_line"],
          "observation_status" => source_unchanged ? "source_unchanged" : "source_changed_during_observation",
          "source_digest_after_runtime" => source_digest_after
        },
        "examples" => static.fetch("examples").map do |ex|
          candidates = runtime_by_line[ex["line"]] || []
          rt = candidates.length == 1 ? candidates.first : nil
          {
            "example_id" => ex["example_id"],
            "runtime_example_id" => rt && rt["id"],
            "status" => if ex["static_skipped"] || (rt && rt["skipped_declared"] == true)
                          "skipped"
                        elsif rt && %w[passed failed pending].include?(rt["status"].to_s)
                          rt["status"]
                        elsif rt
                          "aborted_or_incomplete"
                        else
                          "unknown"
                        end,
            "observation_complete" => runtime["observer_complete"] == true && !rt.nil? && rt["observation_complete"] == true,
            "static_expectation_count" => ex.fetch("expects").length,
            "observed_expectation_call_count" => rt ? Array(rt["expectation_calls"]).length : 0,
            "exception_class" => rt && rt["exception_class"],
            "exception" => rt && rt["exception"],
            "pending_message" => rt && rt["pending_message"],
            "skipped_declared" => rt && rt["skipped_declared"] == true
          }
        end,
        "observation_capabilities" => {
          "same_process_sequential" => true,
          "conditional_reachability" => true,
          "loops_multiple_iterations" => true,
          "failure_abort_not_reached" => true,
          "aggregate_failures" => true,
          "pending_and_skip_distinguished" => true,
          "custom_matcher_execution_observed" => true,
          "retry" => "unsupported_explicitly_unknown",
          "parallel_processes" => "per_process_observation_only_not_merged",
          "multi_thread_expectations_within_one_example" => "unsupported_explicitly_unknown",
          "abrupt_process_termination" => "missing_observer_output_is_unknown"
        },
        "assurance_note" => "Work 1 extracts and reconciles RSpec expectations only. It does NOT claim full specification extraction or implementation proof.",
        "expectations" => expectations
      }
    end

        def check_expectation_passed(exp, observed_val, raised_err)
          return false unless raised_err.nil?
          return true unless exp["extraction_status"] == "extracted"

          matcher_name = exp.dig("matcher", "name")
          polarity = exp.dig("matcher", "polarity")
          expected = exp["expected_value"]

          matched =
            case matcher_name
            when "eq" then observed_val == expected
            when "be" then observed_val.equal?(expected)
            when "eql" then observed_val.eql?(expected)
            when "equal" then RSpecExpectationExtractor.identity_value_holds?(observed_val, expected)
            when "be_a", "be_an", "be_kind_of", "be_instance_of", "be_a_kind_of", "be_an_instance_of", "a_kind_of", "an_instance_of"
              RSpecExpectationExtractor.class_expectation_holds?(matcher_name, observed_val, expected)
            else return false
            end

          polarity == "not_to" ? !matched : matched
        end

        class StaticSpecVisitor < Prism::Visitor
          attr_reader :examples

          def initialize(spec_path, source_digest, revision, input_types_and_units)
            super()
            @spec_path = spec_path
            @source_digest = source_digest
            @revision = revision
            @input_types_and_units = input_types_and_units
            @examples = []
            @example_counter = 0
            @before_hooks = []
          end

          def visit_call_node(node)
            if node.name == :before && node.block
              @before_hooks << RSpecExpectationExtractor.setup_statement_record(node, kind: "before")
            end

            if (EXAMPLE_CALL_NAMES.include?(node.name) || SKIPPED_EXAMPLE_CALL_NAMES.include?(node.name)) && node.block
              @example_counter += 1
              line = node.location.start_line
              desc_arg = node.arguments&.arguments&.first
              desc = desc_arg.is_a?(Prism::StringNode) ? desc_arg.unescaped : node.location.slice.lines.first.to_s.strip
              example_id = "#{RSpecExpectationExtractor.source_identity(@spec_path)}:L#{line}:ex#{@example_counter}"

              local_setup = RSpecExpectationExtractor.local_setup_entries(node.block)
              inner = ExampleBodyVisitor.new(@spec_path, example_id, local_setup: local_setup)
              node.block.accept(inner)

              @examples << {
                "example_id" => example_id,
                "description" => desc,
                "line" => line,
                "static_skipped" => SKIPPED_EXAMPLE_CALL_NAMES.include?(node.name),
                "setup" => @before_hooks.map(&:dup) + inner.setup,
                "preconditions" => inner.preconditions,
                "stubs_and_mocks" => inner.mocks,
                "expects" => inner.expects
              }
              return
            end

            super
          end
        end

        class ExampleBodyVisitor < Prism::Visitor
          attr_reader :expects, :mocks, :setup, :preconditions

          def initialize(spec_path, example_id, local_setup: [])
            super()
            @spec_path = spec_path
            @example_id = example_id
            @expects = []
            @mocks = []
            @setup = local_setup.map(&:dup)
            @preconditions = []
            @exp_seq = 0
          end

          def visit_call_node(node)
            if MOCK_CALL_NAMES.include?(node.name)
              @mocks << {
                "kind" => node.name.to_s,
                "line" => node.location.start_line,
                "excerpt" => node.location.slice.lines.first.to_s.strip[0, 120]
              }
              @preconditions << "mock_dependency:#{node.name}@L#{node.location.start_line}"
            end

            if %i[to not_to to_not].include?(node.name) &&
               node.receiver.is_a?(Prism::CallNode) &&
               node.receiver.name == :expect
              parse_expect_call(node)
              return
            end

            super
          end

          private

          def parse_expect_call(to_node)
            @exp_seq += 1
            expect_node = to_node.receiver
            polarity = to_node.name == :to ? "to" : "not_to"
            matcher_node = to_node.arguments&.arguments&.first
            target_expr = expect_node.arguments&.arguments&.first

            block_expect = !expect_node.block.nil?
            operation = if block_expect
                          { "receiver" => nil, "method" => nil, "args" => [], "all_args_literal" => false, "raw" => expect_node.block.location.slice }
                        else
                          RSpecExpectationExtractor.extract_operation(target_expr)
                        end
            matcher_name = matcher_node.is_a?(Prism::CallNode) ? matcher_node.name : :unknown
            matcher_label = matcher_name.to_s
            identity_matcher = matcher_name == :equal
            comparison = RSpecExpectationExtractor.order_matcher?(matcher_node)
            equality_matcher = RSpecExpectationExtractor.equality_matcher?(matcher_node)
            exist_matcher = RSpecExpectationExtractor.exist_matcher?(matcher_node)
            percent_within_matcher = RSpecExpectationExtractor.percent_within_matcher?(matcher_node)
            within_matcher = RSpecExpectationExtractor.within_matcher?(matcher_node) || percent_within_matcher
            change_by_matcher = RSpecExpectationExtractor.change_by_matcher?(matcher_node)
            change_from_to_matcher = RSpecExpectationExtractor.change_from_to_matcher?(matcher_node)
            change_at_least_matcher = RSpecExpectationExtractor.change_at_least_matcher?(matcher_node)
            change_at_most_matcher = RSpecExpectationExtractor.change_at_most_matcher?(matcher_node)
            change_to_matcher = RSpecExpectationExtractor.change_to_matcher?(matcher_node)
            change_from_matcher = RSpecExpectationExtractor.change_from_matcher?(matcher_node)
            change_matcher = matcher_label == "change" || change_by_matcher || change_from_to_matcher || change_at_least_matcher || change_at_most_matcher || change_to_matcher || change_from_matcher
            compound_matcher = RSpecExpectationExtractor.compound_matcher?(matcher_node)
            predicate_matcher = RSpecExpectationExtractor.predicate_matcher?(matcher_node)
            all_matcher = RSpecExpectationExtractor.all_matcher?(matcher_node)
            between_matcher = RSpecExpectationExtractor.between_matcher?(matcher_node) ||
                              RSpecExpectationExtractor.between_exclusive_matcher?(matcher_node)
            respond_matcher = RSpecExpectationExtractor.respond_to_matcher?(matcher_node)
            cover_matcher = RSpecExpectationExtractor.cover_matcher?(matcher_node)
            frozen_matcher = RSpecExpectationExtractor.frozen_matcher?(matcher_node)
            have_key_matcher = RSpecExpectationExtractor.have_key_matcher?(matcher_node)
            have_value_matcher = RSpecExpectationExtractor.have_value_matcher?(matcher_node)
            matcher_label = "be_within" if within_matcher
            matcher_label = "have_key" if have_key_matcher
            matcher_label = "have_value" if have_value_matcher
            matcher_label = "change" if change_matcher
            matcher_label = "respond_to" if respond_matcher
            collection_matcher = COLLECTION_MATCHERS.include?(matcher_label)
            include_matcher = INCLUDE_MATCHERS.include?(matcher_label)
            matcher_label = "include" if include_matcher
            attributes_matcher = matcher_label == "have_attributes"
            prefix_matcher = PREFIX_MATCHERS.include?(matcher_label)
            empty_matcher = matcher_label == "be_empty"
            match_matcher = matcher_label == "match"
            truthy_matcher = %w[be_truthy be_falsey be_falsy].include?(matcher_label)
            nil_matcher = matcher_label == "be_nil"
            raise_matcher = matcher_label == "raise_error"
            throw_matcher = RSpecExpectationExtractor.throw_symbol_matcher?(matcher_node)
            yield_control_matcher = RSpecExpectationExtractor.yield_control_matcher?(matcher_node)
            yield_count_matcher = RSpecExpectationExtractor.yield_count_matcher?(matcher_node)
            yield_control_matcher ||= yield_count_matcher
            yield_args_matcher = RSpecExpectationExtractor.yield_with_args_matcher?(matcher_node)
            yield_no_args_matcher = RSpecExpectationExtractor.yield_with_no_args_matcher?(matcher_node)
            stdout_matcher = RSpecExpectationExtractor.output_stdout_matcher?(matcher_node)
            stderr_matcher = RSpecExpectationExtractor.output_stderr_matcher?(matcher_node)
            matcher_label = "yield_control" if yield_count_matcher
            matcher_label = "be_between" if RSpecExpectationExtractor.between_exclusive_matcher?(matcher_node)
            partial_matcher = include_matcher || attributes_matcher || prefix_matcher || empty_matcher || match_matcher || within_matcher
            matcher_supported = comparison || equality_matcher || identity_matcher || exist_matcher || throw_matcher || yield_control_matcher || yield_args_matcher || yield_no_args_matcher || stdout_matcher || stderr_matcher || SUPPORTED_VALUE_MATCHERS.include?(matcher_name) || collection_matcher || partial_matcher || truthy_matcher || nil_matcher || change_matcher || raise_matcher || compound_matcher || predicate_matcher || all_matcher || between_matcher || respond_matcher || cover_matcher || frozen_matcher || have_key_matcher || have_value_matcher
            class_matcher = %i[be_a be_an be_kind_of be_instance_of be_a_kind_of be_an_instance_of a_kind_of an_instance_of].include?(matcher_name)

            expected_lit_ok = false
            expected_val = nil
            expected_members = nil
            expected_message = nil
            change_modifier = nil
            yield_modifier = nil
            expected_node = matcher_node.is_a?(Prism::CallNode) ? matcher_node.arguments&.arguments&.first : nil
            matcher_args = matcher_node.is_a?(Prism::CallNode) ? (matcher_node.arguments&.arguments || []) : []
            if matcher_node.is_a?(Prism::CallNode) && compound_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_compound(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && predicate_matcher
              expected_lit_ok = true
              expected_val = true
            elsif matcher_node.is_a?(Prism::CallNode) && all_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_all(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && between_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_between(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && respond_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_respond_to(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && cover_matcher
              expected_lit_ok, expected_val = matcher_args.one? ? RSpecExpectationExtractor.extract_literal(expected_node) : [false, nil]
            elsif matcher_node.is_a?(Prism::CallNode) && frozen_matcher
              expected_lit_ok = true
              expected_val = true
            elsif matcher_node.is_a?(Prism::CallNode) && have_key_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_have_key(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && have_value_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_have_value(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && equality_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
            elsif matcher_node.is_a?(Prism::CallNode) && identity_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
              expected_lit_ok &&= matcher_args.one? && RSpecExpectationExtractor.identity_literal?(expected_val)
            elsif matcher_node.is_a?(Prism::CallNode) && exist_matcher
              expected_lit_ok = true
              expected_val = true
            elsif matcher_node.is_a?(Prism::CallNode) && collection_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_collection_members(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && include_matcher
              expected_lit_ok, expected_members = RSpecExpectationExtractor.extract_include_members(matcher_node)
              # Enumerable#one? counts truthy members, so [false] and [nil] would keep the array as expected_value.
              expected_val = expected_lit_ok && expected_members.size == 1 ? expected_members.first : expected_members
            elsif matcher_node.is_a?(Prism::CallNode) && attributes_matcher
              expected_lit_ok, expected_val = matcher_args.one? ? RSpecExpectationExtractor.extract_include_hash(matcher_args.first) : [false, nil]
              expected_members = expected_lit_ok ? expected_val["entries"] : nil
            elsif matcher_node.is_a?(Prism::CallNode) && prefix_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_prefix_expected_args(matcher_args)
            elsif matcher_node.is_a?(Prism::CallNode) && empty_matcher
              expected_lit_ok = matcher_args.empty? && !matcher_node.block
              expected_val = true if expected_lit_ok
            elsif matcher_node.is_a?(Prism::CallNode) && match_matcher
              expected_lit_ok, expected_val = matcher_args.one? ? RSpecExpectationExtractor.extract_match_expected(expected_node) : [false, nil]
            elsif matcher_node.is_a?(Prism::CallNode) && percent_within_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_percent_within(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && within_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_within(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && truthy_matcher
              expected_lit_ok = matcher_args.empty? && !matcher_node.block
              expected_val = matcher_label == "be_truthy" if expected_lit_ok
            elsif matcher_node.is_a?(Prism::CallNode) && nil_matcher
              expected_lit_ok = matcher_args.empty? && !matcher_node.block
              expected_val = nil
            elsif matcher_node.is_a?(Prism::CallNode) && change_by_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
              change_modifier = "by"
            elsif matcher_node.is_a?(Prism::CallNode) && change_from_to_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_change_from_to(matcher_node)
              change_modifier = "from_to"
            elsif matcher_node.is_a?(Prism::CallNode) && change_at_least_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
              change_modifier = "by_at_least"
            elsif matcher_node.is_a?(Prism::CallNode) && change_at_most_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
              change_modifier = "by_at_most"
            elsif matcher_node.is_a?(Prism::CallNode) && change_to_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
              change_modifier = "to"
            elsif matcher_node.is_a?(Prism::CallNode) && change_from_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_literal(expected_node)
              change_modifier = "from"
            elsif matcher_node.is_a?(Prism::CallNode) && matcher_label == "change"
              expected_lit_ok = true
              expected_val = nil
            elsif matcher_node.is_a?(Prism::CallNode) && raise_matcher
              expected_lit_ok, expected_val, expected_message = RSpecExpectationExtractor.extract_raise_error(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && throw_matcher
              expected_lit_ok, expected_val = matcher_args.one? ? RSpecExpectationExtractor.extract_literal(expected_node) : [false, nil]
              expected_lit_ok &&= expected_val.is_a?(Hash) && expected_val["type"] == "symbol"
            elsif matcher_node.is_a?(Prism::CallNode) && yield_count_matcher
              expected_lit_ok, expected_val, yield_modifier = RSpecExpectationExtractor.extract_yield_count(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && yield_control_matcher
              expected_lit_ok = true
              expected_val = true
            elsif matcher_node.is_a?(Prism::CallNode) && yield_args_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_yield_with_args(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && yield_no_args_matcher
              expected_lit_ok = true
              expected_val = []
            elsif matcher_node.is_a?(Prism::CallNode) && stdout_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_output_stdout(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && stderr_matcher
              expected_lit_ok, expected_val = RSpecExpectationExtractor.extract_output_stderr(matcher_node)
            elsif matcher_node.is_a?(Prism::CallNode) && matcher_args.length == 1
              expected_lit_ok, expected_val = if class_matcher
                                               RSpecExpectationExtractor.extract_class_name(expected_node)
                                             else
                                               RSpecExpectationExtractor.extract_literal(expected_node)
                                             end
            end
            literal_subject_ok = exist_matcher || (matcher_supported && (
              target_expr.equal?(nil) || target_expr.is_a?(Prism::NilNode) || target_expr.is_a?(Prism::FalseNode) ||
              RSpecExpectationExtractor.extract_literal(target_expr).first ||
              RSpecExpectationExtractor.extract_numeric(target_expr).first ||
              RSpecExpectationExtractor.extract_include_hash(target_expr).first ||
              RSpecExpectationExtractor.extract_range(target_expr).first
            ))

            extraction_status = "extracted"
            unsupported_reason = nil
            if !matcher_supported
              extraction_status = "unsupported_matcher"
              unsupported_reason = "matcher `#{matcher_name}` is outside Work 1 initial equality scope (eq/be/eql)"
            elsif compound_matcher && !expected_lit_ok
              extraction_status = "unsupported_matcher"
              unsupported_reason = "compound matcher contains an unsupported or non-literal side"
            elsif all_matcher && !expected_lit_ok
              extraction_status = "unsupported_matcher"
              unsupported_reason = "all matcher contains an unsupported or non-literal inner matcher"
            elsif !expected_lit_ok
              extraction_status = "unsupported_expected_expression"
              unsupported_reason = "expected value is non-literal expression"
            elsif !block_expect && !operation["all_args_literal"] && !literal_subject_ok
              extraction_status = "unsupported_input"
              unsupported_reason = "operation contains non-literal input argument"
            end

            matcher = {
              "polarity" => polarity,
              "name" => matcher_label,
              "supported" => matcher_supported
            }
            matcher["operator"] = matcher_name.to_s if comparison
            matcher["modifier"] = "percent_of" if percent_within_matcher
            matcher["modifier"] = change_modifier if change_modifier
            matcher["modifier"] = yield_modifier if yield_modifier
            matcher["delta"] = expected_val if change_modifier == "by"
            matcher["truthiness_semantics"] = "ruby_truthiness_not_strict_bool" if truthy_matcher

            @expects << {
              "expectation_id" => "#{@example_id}:exp#{@exp_seq}",
              "source_location" => {
                "file" => RSpecExpectationExtractor.source_reference(@spec_path),
                "line" => to_node.location.start_line,
                "start_offset" => to_node.location.start_offset,
                "end_offset" => to_node.location.end_offset
              },
              "operation" => operation,
              "sample_eligible" => RSpecExpectationExtractor.sample_eligible?(target_expr, expected_node),
              "matcher" => matcher,
              "expected_value" => expected_val,
              "expected_message" => expected_message,
              "expected_members" => expected_members,
              "extraction_status" => extraction_status,
              "unsupported_reason" => unsupported_reason
            }
          end
        end

        # Extended RSpec extractor supporting let/let!/subject/before/shared_examples,
        # block matchers (change/raise_error), and Ruby truthiness (be_truthy/be_falsey/nil).
    def extract_extended_rspec(spec_path:, receiver_state: false, target_class: "", target_method: "", target_targets: nil, repo_root: File.expand_path("../..", __dir__), input_types_and_units: {})
      extractor_digest = extractor_source_digest
      source = File.binread(spec_path).force_encoding("utf-8")
      source_digest = Digest::SHA256.hexdigest(source)
      revision = current_revision(repo_root)
      parsed = Prism.parse(source)
      raise "Parse error in #{spec_path}: #{parsed.errors.map(&:message).join('; ')}" unless parsed.errors.empty?

      v = ExtendedRSpecVisitor.new(spec_path, source_digest, revision, input_types_and_units: input_types_and_units)
      parsed.value.accept(v)
      v.resolve_shared_example_setup!

      runtime = observe_isolated_rspec(
        spec_path: spec_path,
        target_class: target_class,
        target_method: target_method,
        target_targets: target_targets,
        receiver_state: receiver_state,
        repo_root: repo_root
      )
      source_unchanged, source_digest_after = source_digest_after_observation(spec_path, source_digest)
      runtime_by_line = runtime.fetch("examples").group_by { |e| e["line_number"] }
      expectations = []
      unmatched_total = 0

      groups = v.expectations.group_by { |exp| exp["example_id"] }.values
      definitions = groups.group_by { |group| group.first["example_line"] }
      groups.flat_map do |group|
        line = group.first["example_line"]
        candidates = runtime_by_line.fetch(line, [])
        next [[group, nil]] unless definitions[line].one?
        next [[group, candidates.first]] if candidates.size <= 1
        next [[group, nil]] unless runtime["rspec_json_present"] && candidates.all? { |row| row["observation_complete"] == true }
        next [[group, nil]] unless candidates.map { |row| row["id"] }.uniq.size == candidates.size

        candidates.map do |row|
          expanded = group.map do |exp|
            exp.merge("example_id" => "#{exp['example_id']}@#{row['id']}",
                      "expectation_id" => "#{exp['expectation_id']}@#{row['id']}")
          end
          [expanded, row]
        end
      end.each do |static_group, rt|
        example_line = static_group.first["example_line"]
        generated = runtime_by_line.fetch(example_line, []).size > 1
        complete = runtime["observer_complete"] == true && !rt.nil? && rt["observation_complete"] == true
        rt_status =
          if rt && %w[passed failed pending].include?(rt["status"].to_s)
            rt["status"]
          else
            "unknown"
          end
        exec_calls = rt ? Array(rt["expectation_calls"]) : []
        mapping, unmatched = map_expectations_to_runtime(static_group, exec_calls, complete)
        unmatched_total += unmatched

        static_group.each_with_index do |exp, idx|
          match = mapping[idx] || { "calls" => [], "status" => "unknown" }
          if generated && match["status"] == "matched" &&
             (static_group.count { |other| expectation_source_key(other) == expectation_source_key(exp) } != 1 ||
              !match["calls"].all? { |call| runtime_call_matches_static_matcher?(call, exp) })
            match = { "status" => "ambiguous", "calls" => [] }
          end
          matched = match["status"] == "matched" && !match["calls"].empty?
          ambiguous = match["status"] == "ambiguous"
          calls = matched && !ambiguous ? match["calls"] : []

          ext_status =
            if exp["extraction_status"] != "extracted"
              exp["extraction_status"]
            elsif ambiguous
              "ambiguous_correspondence"
            else
              exp["extraction_status"]
            end

          exec_status =
            if rt_status == "pending"
              "pending"
            elsif rt_status == "skipped"
              "skipped"
            elsif ambiguous
              "unknown"
            elsif matched
              outcomes = calls.map { |c| c["outcome"] }
              if outcomes.include?("failed")
                "failed"
              elsif outcomes.include?("error")
                "error"
              else
                "passed"
              end
            elsif match["status"] == "not_reached" && complete
              "not_reached"
            else
              "unknown"
            end

          hypothesis_only = %w[pending skipped not_reached unknown].include?(exec_status)
          observed_val, raised_err = matched && !ambiguous ? observed_from_calls(calls) : [nil, nil]
          diff_flag = matched && !ambiguous && observation_differs_from_expectation?(exp, calls)
          evidence = matched && !ambiguous ? build_runtime_evidence(exp, calls, {
            runtime_example_id: (rt && (rt["id"] || "line#{example_line}")) || "unknown",
            example_id: exp["example_id"],
            revision: revision,
            source_digest: source_digest,
            trace_digest: runtime["trace_digest"]
          }) : []

          unsupported_reason = exp["unsupported_reason"]
          if ext_status == "ambiguous_correspondence"
            unsupported_reason = "runtime expectation calls could not be paired uniquely for static expectations in example"
          elsif exec_status == "not_reached" && unsupported_reason.nil?
            unsupported_reason = "not_reached: no runtime expectation execution was observed in the complete example trace"
          elsif exec_status == "unknown" && unsupported_reason.nil?
            unsupported_reason = if runtime["timed_out"]
                                   "runtime observation timed out"
                                 else
                                   rt.nil? ? "missing runtime example observation log" : "runtime observation incomplete or correspondence ambiguous"
                                 end
          elsif hypothesis_only && unsupported_reason.nil?
            unsupported_reason = rt&.dig("pending_message") || "example was #{exec_status} and not executed as active verification"
          end

          expected_observed = matched && calls.all? do |call|
            call["expected_arg_serializable"] == true && call.key?("expected_arg")
          end
          expectations << exp.merge(
            "runtime_expected_value_status" => expected_observed ? "observed" : "unknown",
            "runtime_example_id" => rt && rt["id"],
            "runtime_trace_digest" => runtime["trace_digest"],
            "observed_value" => observed_val,
            "observed_frozen" => matched && !ambiguous ? RSpecExpectationExtractor.observed_frozen_from_calls(calls) : nil,
            "observed_attributes" => matched && !ambiguous ? RSpecExpectationExtractor.observed_attributes_from_calls(calls) : nil,
            "observed_exist" => matched && !ambiguous ? RSpecExpectationExtractor.observed_exist_from_calls(calls) : nil,
            "observed_class" => matched && !ambiguous ? RSpecExpectationExtractor.observed_class_from_calls(calls) : nil,
            "observed_ancestors" => matched && !ambiguous ? RSpecExpectationExtractor.observed_ancestors_from_calls(calls) : nil,
            "observed_thrown" => matched && !ambiguous ? RSpecExpectationExtractor.observed_thrown_from_calls(calls) : nil,
            "observed_yield_count" => matched && !ambiguous ? RSpecExpectationExtractor.observed_yield_count_from_calls(calls) : nil,
            "observed_yielded_args" => matched && !ambiguous ? RSpecExpectationExtractor.observed_yielded_args_from_calls(calls) : nil,
            "observed_output" => matched && !ambiguous ? RSpecExpectationExtractor.observed_output_from_calls(calls) : nil,
            "observed_error_class" => matched && !ambiguous ? RSpecExpectationExtractor.observed_error_class_from_calls(calls) : nil,
            "observed_error_ancestors" => matched && !ambiguous ? calls.find { |call| call.key?("observed_error_ancestors") }&.fetch("observed_error_ancestors") : nil,
            "observed_error_message" => matched && !ambiguous ? RSpecExpectationExtractor.observed_error_message_from_calls(calls) : nil,
            "observed_change_before" => matched && !ambiguous ? RSpecExpectationExtractor.observed_change_before_from_calls(calls) : nil,
            "observed_change_after" => matched && !ambiguous ? RSpecExpectationExtractor.observed_change_after_from_calls(calls) : nil,
            "observed_exception" => raised_err,
            "observation_status" => matched && !ambiguous ? "observed" : (exec_status == "unknown" ? "unknown" : "not_observed"),
            "runtime_match_status" => ambiguous ? "ambiguous" : match["status"],
            "runtime_evidence" => evidence,
            "unmatched_runtime_expectation_calls" => unmatched,
            "observation_differs_from_expectation" => diff_flag,
            "extraction_status" => ext_status,
            "execution_status" => exec_status,
            "hypothesis_only" => hypothesis_only,
            "unsupported_reason" => unsupported_reason
          )
        end
      end

      invalidate_changed_source_observations!(expectations) unless source_unchanged
      counts = {
        "total_expectations" => expectations.length,
        "static_candidates" => v.expectations.length,
        "runtime_confirmed" => expectations.count { |e| Array(e["runtime_evidence"]).any? },
        "success" => expectations.count { |e| e["execution_status"] == "passed" && e["extraction_status"] == "extracted" && !e["hypothesis_only"] },
        "extracted" => expectations.count { |e| e["extraction_status"] == "extracted" },
        "unsupported_matcher" => expectations.count { |e| e["extraction_status"] == "unsupported_matcher" },
        "ambiguous_correspondence" => expectations.count { |e| e["extraction_status"] == "ambiguous_correspondence" },
        "passed" => expectations.count { |e| e["execution_status"] == "passed" },
        "failed" => expectations.count { |e| e["execution_status"] == "failed" },
        "error" => expectations.count { |e| e["execution_status"] == "error" },
        "pending" => expectations.count { |e| e["execution_status"] == "pending" },
        "skipped" => expectations.count { |e| e["execution_status"] == "skipped" },
        "not_reached" => expectations.count { |e| e["execution_status"] == "not_reached" },
        "unknown" => expectations.count { |e| e["execution_status"] == "unknown" }
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "framework" => "rspec",
        "revision" => revision,
        "extractor_sha256" => extractor_digest,
        "spec_path" => source_reference(spec_path),
        "source_digest" => source_digest,
        "source_digest_after_runtime" => source_digest_after,
        "observation_status" => source_unchanged ? "source_unchanged" : "source_changed_during_observation",
        "suite_context" => v.suite_context,
        "counts" => counts,
        "runtime_probe" => {
          "command" => runtime["command"],
          "exit_code" => runtime["exit_code"],
          "timed_out" => runtime["timed_out"] == true,
          "passed" => runtime["timed_out"] != true && runtime["exit_code"] == 0,
          "observer_complete" => runtime["observer_complete"],
          "trace_digest" => runtime["trace_digest"],
          "trace_payload" => runtime["trace_payload"],
          "runtime_environment" => runtime["runtime_environment"],
          "runtime_environment_status" => runtime["runtime_environment_status"],
          "runtime_environment_changed_fields" => runtime["runtime_environment_changed_fields"],
          "source_digest_after_runtime" => source_digest_after,
          "observation_status" => source_unchanged ? "source_unchanged" : "source_changed_during_observation",
          "stderr_first_line" => runtime["stderr_first_line"],
          "rspec_summary" => runtime["rspec_summary"]
        },
        "expectations" => expectations
      }
    end

    MINITEST_OBSERVER_SOURCE = TARGET_OBSERVER_SOURCE + <<~'RUBY'
      # frozen_string_literal: true
      require "json"
      require "digest"
      require "rbconfig"

      module IsolatedMinitestObserver
        extend IsolatedTargetCalls
        SCRIPT_ASSERTION_METHODS = %i[
          assert refute flunk assert_equal refute_equal assert_same refute_same
          assert_operator refute_operator assert_nil refute_nil assert_raises
          assert_throws assert_eq assert_true assert_predicate refute_predicate
          assert_includes refute_includes assert_kind_of refute_kind_of
          assert_instance_of refute_instance_of assert_empty refute_empty
          assert_match refute_match assert_in_delta refute_in_delta
          assert_in_epsilon refute_in_epsilon assert_respond_to refute_respond_to
          assert_output assert_silent assert_path_exists refute_path_exists
          expect_response
        ].to_h { |name| [name, true] }.freeze

        @assertions = []
        @test_results = []
        @mutex = Mutex.new
        @normalized_paths = {}
        @test_path_matches = {}
        @obs_test_path_raw = nil
        @obs_test_path_normalized = nil
        @configured_targets = nil
        @configured_target_keys = nil

        class << self
          attr_reader :assertions, :test_results, :mutex

          def reset!
            @assertions = []
            @test_results = []
          end

          def normalize(path)
            key = path.to_s
            return @normalized_paths[key] if @normalized_paths.key?(key)

            expanded = File.exist?(key) ? File.realpath(key) : File.expand_path(key)
            @normalized_paths[key] = Gem.win_platform? ? expanded.tr("\\", "/").downcase : expanded
          end

          def same_file?(candidate, target)
            return false if candidate.nil? || target.nil?
            return true if candidate == target

            normalize(candidate) == normalize(target)
          end

          def test_file_path?(candidate)
            raw_target = ENV["OBS_TEST_PATH"]
            return false if candidate.nil? || raw_target.nil?

            if raw_target != @obs_test_path_raw
              @obs_test_path_raw = raw_target
              @obs_test_path_normalized = normalize(raw_target)
              @test_path_matches = {}
            end
            return @test_path_matches[candidate] if @test_path_matches.key?(candidate)

            matched = normalize(candidate) == @obs_test_path_normalized
            @test_path_matches[candidate] = matched
          end

          def serialize_value(value)
            case value
            when nil, true, false, Integer, Float
              [true, value]
            when String
              return [false, nil] unless value.encoding == Encoding::UTF_8 && value.valid_encoding?

              [true, String.new(value)]
            when Symbol
              [true, { "type" => "symbol", "name" => value.to_s }]
            when Array
              serialized = []
              value.each do |item|
                ok, item_serialized = serialize_nested_value(item)
                return [false, nil] unless ok

                serialized << item_serialized
              end
              [true, serialized]
            when Hash
              entries = []
              value.each do |key, item|
                return [false, nil] unless key.is_a?(String) || key.is_a?(Symbol)

                ok, item_serialized = serialize_nested_value(item)
                return [false, nil] unless ok

                encoded_key = key.is_a?(Symbol) ? { "type" => "symbol", "name" => key.to_s } : key
                entries << { "key" => encoded_key, "value" => item_serialized }
              end
              [true, { "type" => "hash", "entries" => entries }]
            when Data
              serialized = []
              value.members.each do |member|
                ok, item_serialized = serialize_nested_value(value.public_send(member))
                return [false, nil] unless ok

                serialized << item_serialized
              end
              [true, serialized]
            when Struct
              entries = []
              value.members.each do |member|
                ok, item_serialized = serialize_nested_value(value[member])
                return [false, nil] unless ok

                entries << { "key" => { "type" => "symbol", "name" => member.to_s }, "value" => item_serialized }
              end
              entries.empty? ? [false, nil] : [true, { "type" => "hash", "entries" => entries }]
            when Module
              value.name ? [true, value.name] : [false, nil]
            when Range
              return [false, nil] unless value.begin.is_a?(Integer) && value.end.is_a?(Integer)

              [true, { "type" => "range", "begin" => value.begin, "end" => value.end, "exclusive" => value.exclude_end? }]
            when Regexp
              [true, value.inspect]
            else
              [false, nil]
            end
          end

          def serialize_nested_value(value)
            return [true, { "type" => "symbol", "name" => value.to_s }] if value.is_a?(Symbol)

            serialize_value(value)
          end

          def restricted_eval(bind, raw)
            require "prism"
            parsed = Prism.parse(raw.to_s)
            return [false, nil] unless parsed.errors.empty? && parsed.value.statements.body.one?

            eval_restricted_node(bind, parsed.value.statements.body.first)
          rescue StandardError
            [false, nil]
          end

          def restricted_local(bind, name)
            key = name.to_s
            return @eval_locals[key] if @eval_locals&.key?(key)
            bind.local_variable_get(name)
          end

          def restricted_local?(bind, name)
            key = name.to_s
            (@eval_locals&.key?(key)) || bind.local_variable_defined?(name)
          end

          def simple_block_param(node)
            return unless node.block.is_a?(Prism::BlockNode)
            params = node.block.parameters
            return unless params.is_a?(Prism::BlockParametersNode)
            requireds = params.parameters&.requireds
            return unless requireds&.one? && requireds.first.is_a?(Prism::RequiredParameterNode)
            return unless params.parameters.optionals.empty? && params.parameters.posts.empty? &&
                          params.parameters.keywords.empty? && params.parameters.rest.nil?

            requireds.first.name
          rescue StandardError
            nil
          end

          def eval_restricted_node(bind, node)
            case node
            when Prism::LocalVariableReadNode
              serialize_value(restricted_local(bind, node.name))
            when Prism::ConstantReadNode
              serialize_value(Object.const_get(node.name))
            when Prism::SymbolNode
              serialize_value(node.unescaped.to_sym)
            when Prism::IntegerNode, Prism::StringNode, Prism::TrueNode, Prism::FalseNode, Prism::NilNode
              serialize_value(node.respond_to?(:unescaped) ? node.unescaped : node.value)
            when Prism::ParenthesesNode, Prism::AndNode, Prism::OrNode, Prism::ArrayNode, Prism::ConstantPathNode
              ok, value = eval_restricted_object(bind, node)
              ok ? serialize_value(value) : [false, nil]
            when Prism::CallNode
              return [false, nil] if node.block && !symbol_block_argument?(node) && simple_block_param(node).nil?
              if node.receiver.nil? && node.arguments.nil? && node.block.nil? && restricted_local?(bind, node.name)
                return serialize_value(restricted_local(bind, node.name))
              end

              receiver = if node.receiver
                           ok, value = eval_restricted_object(bind, node.receiver)
                           return [false, nil] unless ok
                           value
                         else
                           bind.receiver
                         end
              args = []
              kwargs = {}
              Array(node.arguments&.arguments).each do |arg|
                if arg.is_a?(Prism::KeywordHashNode)
                  arg.elements.each do |element|
                    return [false, nil] unless element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode)

                    ok, value = eval_restricted_object(bind, element.value)
                    return [false, nil] unless ok

                    kwargs[element.key.unescaped.to_sym] = value
                  end
                else
                  ok, value = eval_restricted_object(bind, arg)
                  return [false, nil] unless ok

                  args << value
                end
              end
              result = restricted_send(bind, receiver, node, args, kwargs)
              serialize_value(result)
            else
              [false, nil]
            end
          rescue StandardError, NameError
            [false, nil]
          end

          def symbol_block_argument?(node)
            node.block.is_a?(Prism::BlockArgumentNode) && node.block.expression.is_a?(Prism::SymbolNode)
          end

          def restricted_send(bind, receiver, node, args, kwargs)
            if symbol_block_argument?(node)
              symbol = node.block.expression.unescaped.to_sym
              kwargs.empty? ? receiver.public_send(node.name, *args, &symbol) : receiver.public_send(node.name, *args, **kwargs, &symbol)
            elsif (param = simple_block_param(node))
              failed = false
              body = node.block.body
              sent = lambda do |item|
                previous = @eval_locals
                @eval_locals = (previous || {}).merge(param.to_s => item)
                ok, value = if body.is_a?(Prism::StatementsNode) && body.body.one?
                              eval_restricted_object(bind, body.body.first)
                            else
                              [false, nil]
                            end
                failed = true unless ok
                value
              ensure
                @eval_locals = previous
              end
              result = kwargs.empty? ? receiver.public_send(node.name, *args, &sent) : receiver.public_send(node.name, *args, **kwargs, &sent)
              raise "block observation incomplete" if failed

              result
            else
              kwargs.empty? ? receiver.public_send(node.name, *args) : receiver.public_send(node.name, *args, **kwargs)
            end
          end

          def eval_restricted_object(bind, node)
            case node
            when Prism::LocalVariableReadNode
              [true, restricted_local(bind, node.name)]
            when Prism::ConstantReadNode
              [true, Object.const_get(node.name)]
            when Prism::SymbolNode
              [true, node.unescaped.to_sym]
            when Prism::IntegerNode, Prism::StringNode, Prism::TrueNode, Prism::FalseNode, Prism::NilNode
              [true, node.respond_to?(:unescaped) ? node.unescaped : node.value]
            when Prism::ParenthesesNode
              return [false, nil] unless node.body.is_a?(Prism::StatementsNode) && node.body.body.one?

              eval_restricted_object(bind, node.body.body.first)
            when Prism::AndNode
              left_ok, left = eval_restricted_object(bind, node.left)
              return [false, nil] unless left_ok
              return [true, left] unless left

              eval_restricted_object(bind, node.right)
            when Prism::OrNode
              left_ok, left = eval_restricted_object(bind, node.left)
              return [false, nil] unless left_ok
              return [true, left] if left

              eval_restricted_object(bind, node.right)
            when Prism::ArrayNode
              values = []
              node.elements.each do |element|
                ok, value = eval_restricted_object(bind, element)
                return [false, nil] unless ok

                values << value
              end
              [true, values]
            when Prism::ConstantPathNode
              parent = if node.parent
                         parent_ok, parent_value = eval_restricted_object(bind, node.parent)
                         return [false, nil] unless parent_ok
                         parent_value
                       else
                         Object
                       end
              [true, parent.const_get(node.name)]
            when Prism::CallNode
              return [false, nil] if node.block && !symbol_block_argument?(node) && simple_block_param(node).nil?
              if node.receiver.nil? && node.arguments.nil? && node.block.nil? && restricted_local?(bind, node.name)
                return [true, restricted_local(bind, node.name)]
              end

              value = if node.receiver
                        recv_ok, receiver = eval_restricted_object(bind, node.receiver)
                        return [false, nil] unless recv_ok
                        receiver
                      else
                        bind.receiver
                      end
              args = []
              kwargs = {}
              Array(node.arguments&.arguments).each do |arg|
                if arg.is_a?(Prism::KeywordHashNode)
                  arg.elements.each do |element|
                    return [false, nil] unless element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode)

                    inner_ok, inner = eval_restricted_object(bind, element.value)
                    return [false, nil] unless inner_ok

                    kwargs[element.key.unescaped.to_sym] = inner
                  end
                else
                  inner_ok, inner = eval_restricted_object(bind, arg)
                  return [false, nil] unless inner_ok

                  args << inner
                end
              end
              [true, restricted_send(bind, value, node, args, kwargs)]
            else
              [false, nil]
            end
          rescue StandardError, NameError
            [false, nil]
          end

          def start_assertion(method_name, instance, args, site)
            script_assertion = !instance.is_a?(Minitest::Test)
            expected = %i[assert refute flunk assert_path_exists refute_path_exists].include?(method_name) ? true : args[0]
            expected = args.first(2) if method_name == :assert_output
            expected = ["", ""] if method_name == :assert_silent
            comparison = %i[assert_operator refute_operator].include?(method_name)
            expected = args[2] if comparison
            predicate = %i[assert_predicate refute_predicate].include?(method_name)
            expected = true if predicate
            membership = %i[assert_includes refute_includes].include?(method_name)
            expected = args[1] if membership
            respond_to = %i[assert_respond_to refute_respond_to].include?(method_name)
            expected = args[1] if respond_to
            expected = args[0] if method_name == :assert_throws
            if method_name == :assert_raises && args.length > 1 && args.all? { |exception_class| exception_class.is_a?(Module) && exception_class.name }
              expected = args.map(&:name)
            end
            numeric_tolerance = %i[assert_in_delta refute_in_delta assert_in_epsilon refute_in_epsilon].include?(method_name)
            if numeric_tolerance
              expected = { "comparison" => method_name.to_s.include?("epsilon") ? "relative_delta" : "absolute_delta",
                           "value" => args[0], "tolerance" => args.length >= 3 ? args[2] : 0.001 }
            end
            identity_check = %i[assert_same refute_same].include?(method_name)
            expected_exception_message_pattern = args[1].inspect if method_name == :assert_raises && args[1].is_a?(Regexp)
            empty_check = %i[assert_empty refute_empty].include?(method_name)
            expected = true if empty_check
            ok_expected, serialized_expected = serialize_value(expected)
            actual = if %i[assert_path_exists refute_path_exists].include?(method_name)
                       args[0]
                     else
                       method_name == :flunk ? false : (%i[assert refute assert_nil refute_nil assert_predicate refute_predicate assert_same refute_same].include?(method_name) ? args[0] : args[1])
                     end
            actual = nil if %i[assert_output assert_silent].include?(method_name)
            actual = args[0] if comparison || membership || empty_check
            actual = args[0] if respond_to
            actual = args[1] if numeric_tolerance
            actual = nil if method_name == :assert_throws
            actual = args[0].public_send(args[1]) if predicate && args[0].respond_to?(args[1])
            sample = take_sample(site, expected, predicate ? args[0] : actual)
            target_cursor = current_target_calls.size
            sample["operator"] = args[1].to_s if sample && predicate
            sample["operator"] = args[1].to_s if sample && comparison
            ok_actual, serialized_actual = serialize_value(actual)
            record = {
              "test_class" => script_assertion ? "script" : instance.class.name.to_s,
              "test_name" => script_assertion ? "script" : (instance.respond_to?(:name) ? instance.name.to_s : nil),
              "method" => method_name.to_s,
              "predicate" => (predicate ? args[1].to_s : nil),
              "call_site" => {
                "file" => site ? File.expand_path(site.absolute_path || site.path) : nil,
                "line" => site ? site.lineno : nil
              },
              "expected_arg" => serialized_expected,
              "expected_exception_message_pattern" => expected_exception_message_pattern,
              "identity_match" => identity_check ? args[0].equal?(args[1]) : nil,
              "sample" => sample,
              "target_cursor" => target_cursor,
              "expected_arg_serializable" => ok_expected,
              "actual_arg" => serialized_actual,
              "actual_arg_serializable" => ok_actual,
              "observed_class" => (actual.class.name if actual.class.name.is_a?(String) && !actual.class.name.empty?),
              "observed_ancestors" => actual.class.ancestors.filter_map { |mod| mod.name if mod.name.is_a?(String) && !mod.name.empty? },
              "outcome" => nil,
              "exception" => nil,
              "attempt" => 1,
              "iteration" => nil
            }
            @mutex.synchronize { @assertions << record }
            record
          end

          def start_spec_expectation(method_name, expectation, args, site)
            context = expectation.ctx
            actual = expectation.target
            expected = args.first
            ok_expected, serialized_expected = serialize_value(expected)
            ok_actual, serialized_actual = serialize_value(actual)
            record = {
              "test_class" => context.class.name.to_s,
              "test_name" => context.respond_to?(:name) ? context.name.to_s : nil,
              "spec_expectation" => true,
              "method" => method_name.to_s,
              "call_site" => {
                "file" => site ? File.expand_path(site.absolute_path || site.path) : nil,
                "line" => site ? site.lineno : nil
              },
              "expected_arg" => serialized_expected,
              "sample" => nil,
              "expected_arg_serializable" => ok_expected,
              "actual_arg" => serialized_actual,
              "actual_arg_serializable" => ok_actual,
              "observed_class" => (actual.class.name if actual.class.name.is_a?(String) && !actual.class.name.empty?),
              "observed_ancestors" => actual.class.ancestors.filter_map { |mod| mod.name if mod.name.is_a?(String) && !mod.name.empty? },
              "outcome" => nil,
              "exception" => nil,
              "attempt" => 1
            }
            (Thread.current[:rails_formal_minitest_spec_expectations] ||= []) << record
            @mutex.synchronize { @assertions << record }
            record
          end

          def finish_spec_expectation(record)
            stack = Thread.current[:rails_formal_minitest_spec_expectations]
            return unless stack

            stack.delete_at(stack.rindex(record)) if stack.include?(record)
            Thread.current[:rails_formal_minitest_spec_expectations] = nil if stack.empty?
          end

          def current_spec_expectation
            Array(Thread.current[:rails_formal_minitest_spec_expectations]).last
          end

          def finish_assertion(record, outcome, error, returned)
            ok_ret, serialized_ret = serialize_value(returned)
            record["outcome"] = outcome
            record["exception"] = error
            target_calls = current_target_calls.drop(record.fetch("target_cursor", current_target_calls.size))
            if target_calls.one?
              target_call = target_calls.first
              if target_call["args_serializable"] && target_call["kwargs"].empty?
                record["observed_invocation"] = {
                  "class" => target_call["target_class"], "method" => target_call["target_method"],
                  "args" => target_call["args"], "raised" => target_call["raised"]
                }
              end
            end
            if %w[assert_same refute_same].include?(record["method"])
              record["identity_match"] = if record["method"] == "assert_same"
                                           outcome == "passed"
                                         else
                                           outcome != "passed"
                                         end
            end
            record["returned_serializable"] = ok_ret
            record["returned"] = serialized_ret
            if %w[assert_output assert_silent].include?(record["method"]) && record.key?("captured_stdout")
              record["actual_arg"] = { "stdout" => record["captured_stdout"], "stderr" => record["captured_stderr"] }
              record["actual_arg_serializable"] = true
              target_calls = current_target_calls.drop(record.fetch("target_cursor", current_target_calls.size))
              if target_calls.one?
                target_call = target_calls.first
                record["block_target_sample"] = { "args" => target_call["args"] } if
                  target_call["args_serializable"] && target_call["kwargs"].empty? && target_call["sample_types"] && target_call["raised"].nil?
              end
              if record["method"] == "assert_silent" && (record["captured_stdout"] != "" || record["captured_stderr"] != "")
                record["outcome"] = "failed"
                record["exception"] ||= "Minitest::Assertion: expected silent output"
              end
            elsif record["method"] == "assert_raises" && returned.is_a?(Exception)
              record["actual_arg"] = returned.class.name
              record["actual_arg_serializable"] = true
            elsif record["method"] == "assert_throws" && ok_ret
              record["actual_arg"] = serialized_ret
              record["actual_arg_serializable"] = true
            elsif record["method"] == "must_raise" && returned.is_a?(Exception)
              record["actual_arg"] = returned.class.name
              record["actual_arg_serializable"] = true
              record["exception_message"] = returned.message
            elsif record["method"] == "must_throw" && ok_ret
              record["actual_arg"] = serialized_ret
              record["actual_arg_serializable"] = true
            elsif record["method"] == "must_be_silent" && ok_ret
              record["actual_arg"] = serialized_ret
              record["actual_arg_serializable"] = true
            elsif record["method"] == "must_output" && ok_ret
              record["actual_arg"] = serialized_ret
              record["actual_arg_serializable"] = true
            elsif %w[must_pattern_match wont_pattern_match].include?(record["method"]) && ok_ret
              record["actual_arg"] = serialized_ret
              record["actual_arg_serializable"] = true
            end
            finish_spec_expectation(record) if record["spec_expectation"] == true
          end

          def record_captured_output(stdout, stderr)
            record = current_spec_expectation
            return unless record && record["method"] == "must_output"

            record["captured_stdout"] = stdout.to_s
            record["captured_stderr"] = stderr.to_s
          end

          def record_test_result(instance, result)
            record = {
              "test_class" => instance.class.name.to_s,
              "test_name" => instance.respond_to?(:name) ? instance.name.to_s : nil,
              "passed" => result.respond_to?(:passed?) ? result.passed? : false,
              "skipped" => result.respond_to?(:skipped?) ? result.skipped? : false,
              "failure_count" => result.respond_to?(:failures) ? result.failures.length : nil
            }
            @mutex.synchronize { @test_results << record }
          end

          def script_assertion?(method_name, defined_path)
            SCRIPT_ASSERTION_METHODS.key?(method_name.to_sym) && test_file_path?(defined_path)
          end

          def configured_targets
            return @configured_targets if @configured_targets

            parsed = begin
              JSON.parse(ENV.fetch("OBS_TARGETS_JSON", "[]"))
            rescue JSON::ParserError
              []
            end
            parsed = [] unless parsed.is_a?(Array)
            targets = parsed.empty? ? [{ "class" => ENV["OBS_TARGET_CLASS"], "method" => ENV["OBS_TARGET_METHOD"] }] : parsed
            targets = targets.select do |target|
              target.is_a?(Hash) &&
                target["class"].is_a?(String) && !target["class"].empty? &&
                target["method"].is_a?(String) && !target["method"].empty?
            end
            @configured_target_keys = targets.map { |target| [target["class"].to_s, target["method"].to_s] }.uniq
            @configured_targets = targets
          end

          def all_configured_targets_hooked?
            return true if configured_targets.empty?
            return false unless defined?(@hooked) && @hooked

            @configured_target_keys.all? { |key| @hooked.include?(key) }
          end

          def install_configured_hooks!
            return if all_configured_targets_hooked?

            install_hooks!(configured_targets)
          end

          def start_script_assertion(method_name, args, site)
            predicate = %i[assert_predicate refute_predicate].include?(method_name)
            expected = %i[assert refute assert_true flunk assert_path_exists refute_path_exists assert_predicate refute_predicate].include?(method_name) ? true : args[0]
            expected = args.first(2) if method_name == :assert_output
            expected = ["", ""] if method_name == :assert_silent
            expected = args[4] if method_name == :expect_response
            comparison = %i[assert_operator refute_operator].include?(method_name)
            expected = args[2] if comparison
            membership = %i[assert_includes refute_includes].include?(method_name)
            expected = args[1] if membership
            respond_to = %i[assert_respond_to refute_respond_to].include?(method_name)
            expected = args[1] if respond_to
            expected = args[0] if method_name == :assert_throws
            message_pattern = args[1].inspect if method_name == :assert_raises && args[1].is_a?(Regexp)
            if method_name == :assert_raises && args.length > 1 && args.all? { |exception_class| exception_class.is_a?(Module) && exception_class.name }
              expected = args.map(&:name)
            end
            numeric_tolerance = %i[assert_in_delta refute_in_delta assert_in_epsilon refute_in_epsilon].include?(method_name)
            if numeric_tolerance
              expected = { "comparison" => method_name.to_s.include?("epsilon") ? "relative_delta" : "absolute_delta",
                           "value" => args[0], "tolerance" => args.length >= 3 ? args[2] : 0.001 }
            end
            identity_check = %i[assert_same refute_same].include?(method_name)
            empty_check = %i[assert_empty refute_empty].include?(method_name)
            expected = true if empty_check
            ok_expected, serialized_expected = serialize_value(expected)
            actual = if predicate && args[0].respond_to?(args[1])
                       args[0].public_send(args[1])
                     elsif predicate
                       args[0]
                     elsif %i[assert_path_exists refute_path_exists].include?(method_name)
                       args[0]
                     else
                       method_name == :flunk ? false : (%i[assert refute assert_nil refute_nil assert_true assert_same refute_same].include?(method_name) ? args[0] : args[1])
                     end
            actual = nil if %i[assert_output assert_silent].include?(method_name)
            actual = args[4] if method_name == :expect_response
            actual = args[0] if comparison || membership || empty_check
            actual = args[0] if respond_to
            actual = args[1] if numeric_tolerance
            actual = nil if method_name == :assert_throws
            ok_actual, serialized_actual = serialize_value(actual)
            sample = take_sample(site, expected, actual)
            sample["operator"] = args[1].to_s if sample && comparison
            record = {
              "test_class" => "script",
              "test_name" => "script",
              "method" => method_name.to_s,
              "predicate" => (args[1].to_s if predicate),
              "call_site" => {
                "file" => site ? File.expand_path(site.absolute_path || site.path) : nil,
                "line" => site ? site.lineno : nil
              },
              "expected_arg" => serialized_expected,
              "expected_exception_message_pattern" => message_pattern,
              "identity_match" => identity_check ? args[0].equal?(args[1]) : nil,
              "target_cursor" => current_target_calls.size,
              "observed_invocation" => nil,
              "sample" => sample,
              "expected_arg_serializable" => ok_expected,
              "actual_arg" => serialized_actual,
              "actual_arg_serializable" => ok_actual,
              "observed_class" => (actual.class.name if actual.class.name.is_a?(String) && !actual.class.name.empty?),
              "observed_ancestors" => actual.class.ancestors.filter_map { |mod| mod.name if mod.name.is_a?(String) && !mod.name.empty? },
              "outcome" => nil,
              "exception" => nil,
              "attempt" => 1,
              "iteration" => nil
            }
            @mutex.synchronize { @assertions << record }
            record
          end
        end
      end

      UNLESS_CHECKS = begin
        path = ENV["OBS_UNLESS_LINES"]
        path && File.file?(path) ? JSON.parse(File.read(path)) : []
      end
      UNLESS_CHECKS_BY_LINE = UNLESS_CHECKS.group_by { |check| check["line"] }.freeze
      SCRIPT_ASSERTION_STACK = []

      at_exit do
        File.write(ENV.fetch("OBS_OUTPUT_PATH"), JSON.pretty_generate({
          "observer_complete" => true,
          "runtime_environment" => {
            "ruby_engine" => RUBY_ENGINE,
            "ruby_version" => RUBY_VERSION,
            "ruby_patchlevel" => RUBY_PATCHLEVEL,
            "ruby_description" => RUBY_DESCRIPTION,
            "ruby_executable_sha256" => Digest::SHA256.file(RbConfig.ruby).hexdigest,
            "minitest_version" => Minitest::VERSION
          },
          "assertions" => IsolatedMinitestObserver.assertions,
          "test_results" => IsolatedMinitestObserver.test_results
        }))
      end

      require "minitest/autorun"
      require "minitest/spec"

      IsolatedMinitestObserver.install_configured_hooks!

      module MinitestAssertionProbe
        %i[assert refute flunk assert_equal refute_equal assert_same refute_same assert_operator refute_operator assert_nil refute_nil assert_raises assert_throws assert_eq assert_true assert_includes refute_includes assert_kind_of refute_kind_of assert_instance_of refute_instance_of assert_empty refute_empty assert_match refute_match assert_in_delta refute_in_delta assert_in_epsilon refute_in_epsilon assert_predicate refute_predicate assert_respond_to refute_respond_to assert_output assert_silent assert_path_exists refute_path_exists assert_pattern refute_pattern].each do |method_name|
          define_method(method_name) do |*args, **kwargs, &blk|
            site = caller_locations(1, 1).first
            unless is_a?(Minitest::Test)
              next kwargs.empty? ? super(*args, &blk) : super(*args, **kwargs, &blk)
            end
            if Thread.current[:rails_formal_minitest_assertion]
              next kwargs.empty? ? super(*args, &blk) : super(*args, **kwargs, &blk)
            end
            unless site && IsolatedMinitestObserver.test_file_path?(site.absolute_path || site.path)
              next kwargs.empty? ? super(*args, &blk) : super(*args, **kwargs, &blk)
            end
            record = IsolatedMinitestObserver.start_assertion(method_name, self, args, site)
            previous_assertion = Thread.current[:rails_formal_minitest_assertion]
            Thread.current[:rails_formal_minitest_assertion] = record
            outcome = "passed"
            error = nil
            returned = nil
            begin
              returned = kwargs.empty? ? super(*args, &blk) : super(*args, **kwargs, &blk)
            rescue Minitest::Assertion => e
              outcome = "failed"
              error = "#{e.class}: #{e.message.lines.first.to_s.strip}"
              raise
            rescue Exception => e
              outcome = "error"
              error = "#{e.class}: #{e.message.lines.first.to_s.strip}"
              raise
            ensure
              Thread.current[:rails_formal_minitest_assertion] = previous_assertion
              IsolatedMinitestObserver.finish_assertion(record, outcome, error, returned)
            end
          end
        end
      end
      Minitest::Test.prepend(MinitestAssertionProbe)
      Minitest::Assertions.prepend(MinitestAssertionProbe)

      module MinitestSpecExpectationProbe
        %i[must_equal wont_equal must_be wont_be must_be_empty wont_be_empty must_be_nil wont_be_nil
           must_be_kind_of wont_be_kind_of must_be_instance_of wont_be_instance_of must_include wont_include
           must_match wont_match must_respond_to wont_respond_to must_raise must_throw must_output must_be_silent
           must_pattern_match must_be_same_as wont_be_same_as must_be_close_to wont_be_close_to
           must_be_within_delta wont_be_within_delta must_be_within_epsilon wont_be_within_epsilon
           wont_pattern_match path_must_exist path_wont_exist].each do |method_name|
          next unless Minitest::Expectation.method_defined?(method_name)

          define_method(method_name) do |*args, **kwargs, &block|
            site = caller_locations(1, 1).first
            unless site && IsolatedMinitestObserver.test_file_path?(site.absolute_path || site.path)
              next kwargs.empty? ? super(*args, &block) : super(*args, **kwargs, &block)
            end
            record = IsolatedMinitestObserver.start_spec_expectation(method_name, self, args, site)
            original_target = target
            if method_name == :must_raise && original_target.respond_to?(:call)
              self.target = proc do |*target_args, **target_kwargs, &target_block|
                begin
                  if target_kwargs.empty?
                    original_target.call(*target_args, &target_block)
                  else
                    original_target.call(*target_args, **target_kwargs, &target_block)
                  end
                rescue Exception => raised
                  record["raised_exception_class"] = raised.class.name
                  record["raised_exception_message"] = raised.message.to_s
                  raise
                end
              end
            end
            outcome = "passed"
            error = nil
            returned = nil
            begin
              returned = kwargs.empty? ? super(*args, &block) : super(*args, **kwargs, &block)
            rescue Minitest::Assertion => e
              outcome = "failed"
              error = "#{e.class}: #{e.message.lines.first.to_s.strip}"
              raise
            rescue Exception => e
              outcome = "error"
              error = "#{e.class}: #{e.message.lines.first.to_s.strip}"
              raise
            ensure
              self.target = original_target if method_name == :must_raise
              IsolatedMinitestObserver.finish_assertion(record, outcome, error, returned)
            end
          end
        end
      end
      Minitest::Expectation.prepend(MinitestSpecExpectationProbe)

      module MinitestSpecOutputCaptureProbe
        def capture_io(*args, **kwargs, &block)
          result = kwargs.empty? ? super(*args, &block) : super(*args, **kwargs, &block)
          IsolatedMinitestObserver.record_captured_output(result[0], result[1])
          record = Thread.current[:rails_formal_minitest_assertion]
          if record && %w[assert_output assert_silent].include?(record["method"])
            record["captured_stdout"] = result[0].to_s
            record["captured_stderr"] = result[1].to_s
          end
          result
        end
      end
      Minitest::Test.prepend(MinitestSpecOutputCaptureProbe)
      Minitest::Assertions.prepend(MinitestSpecOutputCaptureProbe)

      module MinitestTestRunProbe
        def run
          IsolatedMinitestObserver.install_configured_hooks!
          IsolatedMinitestObserver.reset_target_calls
          result = super
          IsolatedMinitestObserver.record_test_result(self, result)
          result
        end
      end
      Minitest::Test.prepend(MinitestTestRunProbe)

      TracePoint.new(:call, :return, :raise) do |tp|
        case tp.event
        when :call
          next unless SCRIPT_ASSERTION_STACK.empty?
          next unless IsolatedMinitestObserver::SCRIPT_ASSERTION_METHODS.key?(tp.method_id)
          next if defined?(Minitest::Test) && Minitest::Test === tp.self

          site = caller_locations(1, 12).find do |loc|
            IsolatedMinitestObserver.test_file_path?(loc.absolute_path || loc.path) &&
              loc.base_label != tp.method_id.to_s
          end
          next unless site && IsolatedMinitestObserver.script_assertion?(tp.method_id, site.absolute_path || site.path)

          args = tp.parameters.filter_map do |kind, name|
            next unless name && %i[req opt rest].include?(kind)

            value = tp.binding.local_variable_get(name)
            kind == :rest ? value : [value]
          rescue NameError
            nil
          end.flatten(1)
          record = IsolatedMinitestObserver.start_script_assertion(tp.method_id, args, site)
          record["receiver_id"] = tp.self.object_id
          SCRIPT_ASSERTION_STACK << record
        when :return
          record = SCRIPT_ASSERTION_STACK.last
          next unless record && record["method"] == tp.method_id.to_s && record["receiver_id"] == tp.self.object_id

          SCRIPT_ASSERTION_STACK.pop
          if record
            outcome = record["pending_exception"] ? "failed" : "passed"
            IsolatedMinitestObserver.finish_assertion(record, outcome, record["pending_exception"], tp.return_value)
          end
        when :raise
          record = SCRIPT_ASSERTION_STACK.last
          next unless record

          if record["method"] != "assert_raises" && tp.raised_exception.is_a?(Minitest::Assertion)
            record["pending_exception"] = "#{tp.raised_exception.class}: #{tp.raised_exception.message.to_s.lines.first.to_s.strip}"
            next
          end
          next unless record && record["method"] == tp.method_id.to_s && record["receiver_id"] == tp.self.object_id

          if record["method"] == "assert_raises"
            record["pending_exception"] = "#{tp.raised_exception.class}: #{tp.raised_exception.message.to_s.lines.first.to_s.strip}"
            next
          end

          SCRIPT_ASSERTION_STACK.pop
          IsolatedMinitestObserver.finish_assertion(record, "failed", "#{tp.raised_exception.class}: #{tp.raised_exception.message.to_s.lines.first.to_s.strip}", nil) if record
        end
      end.enable

      TracePoint.new(:return) do |tp|
        record = SCRIPT_ASSERTION_STACK.last
        next unless record && tp.method_id == :capture_io
        next unless %w[assert_output assert_silent].include?(record["method"])

        streams = tp.return_value
        next unless streams.is_a?(Array) && streams.length >= 2

        record["captured_stdout"] = streams[0].to_s
        record["captured_stderr"] = streams[1].to_s
      end.enable

      TracePoint.new(:raise) do |tp|
        next if SCRIPT_ASSERTION_STACK.empty?
        record = SCRIPT_ASSERTION_STACK.reverse.find { |row| row["method"] == "assert_raises" }
        next unless record

        record["actual_arg"] = tp.raised_exception.class.name
        record["actual_arg_serializable"] = true
      end.enable

      TracePoint.new(:line) do |tp|
        next unless IsolatedMinitestObserver.test_file_path?(tp.path)
        pending = SCRIPT_ASSERTION_STACK.last
        if pending && pending["method"] == "assert_raises" && pending["pending_exception"]
          assertion_still_running = caller_locations(0, 32).any? { |location| location.base_label == "assert_raises" }
          unless assertion_still_running
            SCRIPT_ASSERTION_STACK.pop
            IsolatedMinitestObserver.finish_assertion(pending, "failed", pending["pending_exception"], nil)
          end
        end
        IsolatedMinitestObserver.install_configured_hooks!
        line_checks = UNLESS_CHECKS_BY_LINE[tp.lineno]
        next unless line_checks

        observed = {}
        line_checks.each do |check|
          ok, value = IsolatedMinitestObserver.restricted_eval(tp.binding, check["raw"])
          observed[check["raw"]] = { "ok" => ok, "value" => value }
        end
        IsolatedMinitestObserver.mutex.synchronize do
          IsolatedMinitestObserver.assertions << {
            "test_class" => "script", "test_name" => "script", "method" => "unless_equal",
            "call_site" => { "file" => File.expand_path(tp.path), "line" => tp.lineno },
            "observed" => observed, "sample" => nil, "outcome" => "passed", "exception" => nil,
            "attempt" => 1, "observation_kind" => "line_locals"
          }
        end
      end.enable
    RUBY

    # Static-only Minitest extraction (no child process execution). Used by the
    # evidence verifier to independently recompute static expectation fields.
    def extract_minitest_static(test_path:, revision:, input_types_and_units: {})
      source = File.binread(test_path).force_encoding("utf-8")
      source_digest = Digest::SHA256.hexdigest(source)
      parsed = Prism.parse(source)
      raise "Parse error in #{test_path}: #{parsed.errors.map(&:message).join('; ')}" unless parsed.errors.empty?

      visitor = MinitestVisitor.new(test_path, source_digest, revision,
                                    input_types_and_units: input_types_and_units, program: parsed.value)
      parsed.value.accept(visitor)
      setup_by_class = visitor.setup_methods.group_by { |method| method["class"] }
      visitor.expectations.each do |expectation|
        klass = visitor.expectation_classes[expectation["expectation_id"]]
        methods = if klass && setup_by_class.key?(klass)
                    setup_by_class[klass]
                  elsif klass.nil?
                    visitor.setup_methods
                  else
                    []
                  end
        setup_entries = methods.map do |method|
          { "kind" => "setup_method", "name" => method["name"], "line" => method["line"],
            "class" => method["class"] }.compact
        end
        expectation["setup"] = (setup_entries + Array(expectation["setup"])).uniq
      end
      visitor.expectations
    end

    # Minitest expectation extractor preserving sequential state within multi-assertion test methods.
    def extract_minitest_static_expectations(test_path:, input_types_and_units: {})
      extract_minitest_static(
        test_path: test_path,
        revision: current_revision(File.expand_path("../..", __dir__)),
        input_types_and_units: input_types_and_units
      )
    end

    def extract_minitest(test_path:, receiver_state: false, target_class: nil, target_method: nil, target_targets: nil, repo_root: File.expand_path("../..", __dir__), input_types_and_units: {})
      extractor_digest = extractor_source_digest
      source = File.binread(test_path).force_encoding("utf-8")
      source_digest = Digest::SHA256.hexdigest(source)
      revision = current_revision(repo_root)
      parsed = Prism.parse(source)
      raise "Parse error in #{test_path}: #{parsed.errors.map(&:message).join('; ')}" unless parsed.errors.empty?

      v = MinitestVisitor.new(test_path, source_digest, revision, input_types_and_units: input_types_and_units, program: parsed.value)
      parsed.value.accept(v)

      setup_by_class = v.setup_methods.group_by { |m| m["class"] }
      v.expectations.each do |exp|
        klass = v.expectation_classes[exp["expectation_id"]]
        methods =
          if klass && setup_by_class.key?(klass)
            setup_by_class[klass]
          elsif klass.nil?
            v.setup_methods
          else
            []
          end
        setup_entries = methods.map do |m|
          {
            "kind" => "setup_method",
            "name" => m["name"],
            "line" => m["line"],
            "class" => m["class"]
          }.compact
        end
        exp["setup"] = (setup_entries + Array(exp["setup"])).uniq
      end

      abs_test = File.expand_path(test_path)
      runtime_environment_before = minitest_runtime_environment_binding(
        test_path: abs_test, repo_root: repo_root
      )
      obs_out = nil
      obs_text = nil
      stdout = ""
      stderr = ""
      st = nil
      runtime_timed_out = false
      Dir.mktmpdir("minitest-ext-obs") do |dir|
        obs_out = File.join(dir, "minitest_obs.json")
        obs_rb = File.join(dir, "minitest_observer.rb")
        unless_lines = File.join(dir, "unless_lines.json")
        File.write(obs_rb, MINITEST_OBSERVER_SOURCE, encoding: "utf-8")
        File.write(unless_lines, JSON.generate(v.expectations.filter_map { |exp|
          next unless RSpecExpectationExtractor.unless_matcher?(exp.dig("matcher", "name"))

          { "line" => exp.dig("source_location", "line"), "raw" => exp.dig("operation", "raw"),
            "matcher" => exp.dig("matcher", "name") }
        }))
        env = {
          "OBS_TEST_PATH" => abs_test,
          "OBS_TARGET_CLASS" => target_class.to_s,
          "OBS_RECEIVER_STATE" => receiver_state ? "1" : "0",
          "OBS_TARGET_METHOD" => target_method.to_s,
          "OBS_TARGETS_JSON" => JSON.generate(target_targets || []),
          "OBS_OUTPUT_PATH" => obs_out,
          "OBS_UNLESS_LINES" => unless_lines
        }
        app_gemfile = enclosing_gemfile(abs_test, repo_root)
        command = if app_gemfile
                    env["BUNDLE_GEMFILE"] = app_gemfile
                    runtime_bin = File.dirname(RbConfig.ruby)
                    env["PATH"] = [runtime_bin, ENV.fetch("PATH", "")].reject(&:empty?).join(File::PATH_SEPARATOR)
                    ["bundle", "exec", RbConfig.ruby, "-w", "-r", obs_rb, abs_test]
                  else
                    [RbConfig.ruby, "-w", "-r", obs_rb, abs_test]
                  end
        stdout, stderr, st, runtime_timed_out = capture_runtime(env, *command, chdir: repo_root)
        obs_text = File.file?(obs_out) ? File.read(obs_out, encoding: "utf-8") : nil
      end
      obs = obs_text ? JSON.parse(obs_text) : nil
      trace_payload = obs ? sanitize_runtime_trace(obs) : nil
      source_unchanged, source_digest_after = source_digest_after_observation(abs_test, source_digest)
      observer_complete = !runtime_timed_out && !obs.nil? && obs["observer_complete"] == true
      trace_digest = trace_payload ? Digest::SHA256.hexdigest(JSON.pretty_generate(trace_payload)) : nil
      runtime_observed_environment = trace_payload.is_a?(Hash) ? trace_payload["runtime_environment"] : nil
      runtime_environment = minitest_runtime_environment_binding(
        test_path: abs_test, repo_root: repo_root
      )
      runtime_environment["minitest_version"] = runtime_observed_environment["minitest_version"] if runtime_observed_environment.is_a?(Hash)
      child_ruby_environment_matches = runtime_observed_environment.is_a?(Hash) &&
        %w[ruby_engine ruby_version ruby_patchlevel ruby_description ruby_executable_sha256].all? do |key|
          runtime_observed_environment[key] == runtime_environment[key]
        end
      runtime_environment_status = if runtime_environment_before != runtime_environment.reject { |key, _| key == "minitest_version" }
                                     "changed_during_observation"
                                   elsif !child_ruby_environment_matches || !runtime_environment.key?("minitest_version")
                                     "runtime_environment_mismatch"
                                   else
                                     "unchanged"
                                   end
      assertions = obs ? Array(obs["assertions"]) : []
      test_results = obs ? Array(obs["test_results"]) : []
      if test_results.empty? && !runtime_timed_out && (assertions.any? { |row| row["test_class"] == "script" } || v.expectations.any? { |exp| exp["example_description"] == "script" })
        passed = st&.success? == true
        test_results = [{ "test_class" => "script", "test_name" => "script", "passed" => passed, "skipped" => false, "failure_count" => passed ? 0 : 1 }]
        observed_unless_lines = assertions.any? { |row| row["observation_kind"] == "line_locals" }
        v.expectations.select { |exp| RSpecExpectationExtractor.unless_matcher?(exp.dig("matcher", "name")) }
                      .group_by { |exp| exp.dig("source_location", "line") }
                      .each do |line, line_exps|
          snapshots = assertions.select do |row|
            row["method"] == "unless_equal" && row["observation_kind"] == "line_locals" &&
              row.dig("call_site", "line") == line
          end
          assertions.reject! do |row|
            row["method"] == "unless_equal" && row["observation_kind"] == "line_locals" &&
              row.dig("call_site", "line") == line
          end
          if snapshots.any?
            snapshots.each do |snapshot|
              line_exps.each do |exp|
                raw = exp.dig("operation", "raw")
                snapshot_obs = snapshot.dig("observed", raw) || {}
                observed = snapshot_obs["value"]
                serializable = snapshot_obs["ok"] == true
                truthy = exp.dig("matcher", "name") == "unless_truthy"
                comparable = truthy ? RSpecExpectationExtractor.ruby_truthy?(observed) : observed
                expected = exp["expected_value"]
                outcome = if !serializable
                            "unknown"
                          elsif comparable == expected
                            "passed"
                          else
                            "failed"
                          end
                assertions << {
                  "test_class" => "script", "test_name" => "script", "method" => exp.dig("matcher", "name"),
                  "call_site" => { "file" => abs_test, "line" => line },
                  "actual_arg" => truthy && serializable ? comparable : observed,
                  "actual_arg_serializable" => serializable,
                  "outcome" => outcome,
                  "exception" => nil,
                  "attempt" => 1,
                  "observation_kind" => "line_locals"
                }
              end
            end
          elsif observed_unless_lines
            # The observer captured line-local checks elsewhere in this complete
            # script trace. No event at this source line means this conditional
            # assertion was not reached; leave it unmatched so the source mapper
            # records `not_reached` instead of manufacturing an unknown call.
          end
        end
      end
      results_by_test = test_results.group_by { |r| [r["test_class"], r["test_name"]] }

      expectations = []
      unmatched_total = 0
      v.expectations.group_by { |e| [e["example_id"], e["example_description"]] }.each do |(_example_id, test_name), static_group|
        klass = v.expectation_classes[static_group.first.fetch("expectation_id")]&.delete_prefix("::")
        script = static_group.all? { |exp| exp["example_description"] == "script" }
        minitest_spec = static_group.any? { |exp| exp.dig("matcher", "framework") == "minitest_spec" }
        keys = if minitest_spec
                 lines = static_group.map { |exp| exp.dig("source_location", "line") }.uniq
                 assertions.filter_map do |assertion|
                   next unless lines.include?(assertion.dig("call_site", "line"))

                   [assertion["test_class"], assertion["test_name"]]
                 end.uniq
               elsif script
                 results_by_test.key?(["script", "script"]) ? [["script", "script"]] : []
               else
                 results_by_test.keys.select do |runtime_class, name|
                   name == test_name && (klass.nil? || runtime_class == klass || runtime_class.end_with?("::#{klass}"))
                 end
               end
        key = keys.one? ? keys.first : nil
        test_result = key && results_by_test.fetch(key).first
        candidates = assertions.select { |a| [a["test_class"], a["test_name"]] == key }
        complete = observer_complete && !test_result.nil?
        test_status =
          if test_result.nil?
            "unknown"
          elsif test_result["skipped"]
            "skipped"
          elsif test_result["passed"]
            "passed"
          else
            "failed"
          end

        runtime_calls = candidates.map do |a|
          {
            "call_site" => a["call_site"],
            "verb" => "assert",
            "matcher_class" => a["method"],
            "sample" => a["sample"],
            "block_target_sample" => a["block_target_sample"],
            "target_serializable" => a["actual_arg_serializable"] == true,
            "observed_target" => a["actual_arg"],
            "observed_class" => a["observed_class"],
            "observed_ancestors" => a["observed_ancestors"],
            "outcome" => a["outcome"],
            "exception" => a["exception"],
            "exception_message" => a["exception_message"],
            "raised_exception_class" => a["raised_exception_class"],
            "raised_exception_message" => a["raised_exception_message"],
            "captured_output" => (a.key?("captured_stdout") ? { "stdout" => a["captured_stdout"], "stderr" => a["captured_stderr"] } : nil),
            "attempt" => a["attempt"] || 1,
            "observation_kind" => a["observation_kind"],
            "expected_arg" => a["expected_arg"],
            "expected_arg_serializable" => a["expected_arg_serializable"] == true,
            "expected_exception_message_pattern" => a["expected_exception_message_pattern"],
            "observed_invocation" => a["observed_invocation"],
            "identity_match" => if %w[assert_same refute_same].include?(a["method"])
              a["method"] == "assert_same" ? a["outcome"] == "passed" : a["outcome"] != "passed"
            else
              a["identity_match"]
            end
          }
        end
        # Runtime identity is meaningful only for identity assertions; the observer
        # records the direct object comparison before Minitest evaluates its matcher.
        mapping, unmatched = map_expectations_to_runtime(static_group, runtime_calls, complete)
        unmatched_total += unmatched

        static_group.each_with_index do |exp, idx|
          match = mapping[idx] || { "calls" => [], "status" => "unknown" }
          matched = match["status"] == "matched" && !match["calls"].empty?
          ambiguous = match["status"] == "ambiguous"
          calls = matched && !ambiguous ? match["calls"] : []

          ext_status =
            if exp["extraction_status"] != "extracted"
              exp["extraction_status"]
            elsif ambiguous
              "ambiguous_correspondence"
            else
              exp["extraction_status"]
            end

          dynamic_path = exp.dig("operation", "kind") == "filesystem_path" && exp.dig("operation").key?("path_expression")
          dynamic_path_observed = matched && calls.all? do |call|
            call["target_serializable"] == true && call["observed_target"].is_a?(String)
          end
          ext_status = "unsupported_expected_expression" if dynamic_path && matched && !dynamic_path_observed
          runtime_expected_value_resolved = ext_status == "unsupported_expected_expression" && matched && !ambiguous &&
            calls.length == 1 && %w[assert_equal refute_equal].include?(exp.dig("matcher", "name")) &&
            calls.first["expected_arg_serializable"] == true && calls.first.key?("expected_arg")
          ext_status = "extracted" if runtime_expected_value_resolved

          exec_status =
            if test_status == "skipped"
              "skipped"
            elsif ambiguous
              "unknown"
            elsif matched
              outcomes = calls.map { |c| c["outcome"] }
              if outcomes.include?("failed")
                "failed"
              elsif outcomes.include?("error")
                "error"
              elsif outcomes.include?("unknown")
                "unknown"
              else
                "passed"
              end
            elsif match["status"] == "not_reached" && complete
              "not_reached"
            else
              "unknown"
            end

          hypothesis_only = %w[pending skipped not_reached unknown].include?(exec_status)
          observed_val, raised_err = matched && !ambiguous ? observed_from_calls(calls) : [nil, nil]
          diff_flag = matched && !ambiguous && observation_differs_from_expectation?(exp, calls)
          evidence = matched && !ambiguous ? build_runtime_evidence(exp, calls, {
            runtime_example_id: "minitest:#{test_name}",
            example_id: exp["example_id"],
            revision: revision,
            source_digest: source_digest,
            trace_digest: trace_digest
          }) : []

          unsupported_reason = exp["unsupported_reason"]
          if ext_status == "ambiguous_correspondence"
            unsupported_reason = "runtime assertions could not be paired uniquely for static assertions in test"
          elsif dynamic_path && matched && !dynamic_path_observed
            unsupported_reason = "dynamic filesystem path did not resolve to a serializable String at runtime"
          elsif runtime_expected_value_resolved
            unsupported_reason = nil
          elsif exec_status == "not_reached" && unsupported_reason.nil?
            unsupported_reason = "not_reached: no runtime assertion was observed in the complete test trace (conditional branch not taken or test terminated before this assertion)"
          elsif exec_status == "unknown" && unsupported_reason.nil?
            unsupported_reason = if runtime_timed_out
                                   "runtime observation timed out"
                                 else
                                   test_result.nil? ? "missing runtime test result" : "runtime observation incomplete or correspondence ambiguous"
                                 end
          elsif exec_status == "skipped" && unsupported_reason.nil?
            unsupported_reason = "test was skipped and not executed as active verification"
          end

          expectations << exp.merge(
            "matcher" => (runtime_expected_value_resolved ? exp.fetch("matcher").merge("supported" => true) : exp.fetch("matcher")),
            "expected_value" => (runtime_expected_value_resolved ? calls.first.fetch("expected_arg") : exp["expected_value"]),
            "expected_value_source" => (runtime_expected_value_resolved ? "source_bound_runtime_assertion_argument" : "static_source"),
            "runtime_example_id" => "minitest:#{test_name}",
            "runtime_trace_digest" => trace_digest,
            "observed_value" => observed_val,
            "observed_class" => matched && !ambiguous ? RSpecExpectationExtractor.observed_class_from_calls(calls) : nil,
            "observed_ancestors" => matched && !ambiguous ? RSpecExpectationExtractor.observed_ancestors_from_calls(calls) : nil,
            "observed_exception" => calls.filter_map { |call| call["raised_exception_class"] }.first || raised_err,
            "observed_exception_message" => calls.filter_map { |call| call["raised_exception_message"] || call["exception_message"] }.first,
            "observed_output" => calls.filter_map { |call| call["captured_output"] }.first,
            "runtime_expected_value" => matched && !ambiguous && calls.all? { |call| call["expected_arg_serializable"] == true } ? calls.first["expected_arg"] : nil,
            "runtime_expected_value_status" => matched && !ambiguous && calls.all? { |call| call["expected_arg_serializable"] == true } ? "observed" : "unknown",
            "runtime_expected_exception_message_pattern" => calls.filter_map { |call| call["expected_exception_message_pattern"] }.first,
            "observed_invocation" => calls.filter_map { |call| call["observed_invocation"] }.first,
            "observed_identity_match" => if matched && !ambiguous && %w[assert_same refute_same].include?(exp.dig("matcher", "name"))
              exp.dig("matcher", "name") == "assert_same" ? calls.all? { |call| call["outcome"] == "passed" } : calls.any? { |call| call["outcome"] != "passed" }
            end,
            "observation_kind" => calls.map { |call| call["observation_kind"] }.compact.first,
            "observation_status" => matched && !ambiguous ? "observed" : (exec_status == "unknown" ? "unknown" : "not_observed"),
            "runtime_match_status" => ambiguous ? "ambiguous" : match["status"],
            "runtime_evidence" => evidence,
            "unmatched_runtime_expectation_calls" => unmatched,
            "observation_differs_from_expectation" => diff_flag,
            "extraction_status" => ext_status,
            "execution_status" => exec_status,
            "hypothesis_only" => hypothesis_only,
            "unsupported_reason" => unsupported_reason
          )
        end
      end

      invalidate_changed_source_observations!(expectations) unless source_unchanged

      counts = {
        "total_expectations" => expectations.length,
        "static_candidates" => expectations.length,
        "runtime_confirmed" => expectations.count { |e| Array(e["runtime_evidence"]).any? },
        "success" => expectations.count { |e| e["execution_status"] == "passed" && e["extraction_status"] == "extracted" && !e["hypothesis_only"] },
        "extracted" => expectations.count { |e| e["extraction_status"] == "extracted" },
        "unsupported_matcher" => expectations.count { |e| e["extraction_status"] == "unsupported_matcher" },
        "ambiguous_correspondence" => expectations.count { |e| e["extraction_status"] == "ambiguous_correspondence" },
        "passed" => expectations.count { |e| e["execution_status"] == "passed" },
        "failed" => expectations.count { |e| e["execution_status"] == "failed" },
        "error" => expectations.count { |e| e["execution_status"] == "error" },
        "pending" => expectations.count { |e| e["execution_status"] == "pending" },
        "skipped" => expectations.count { |e| e["execution_status"] == "skipped" },
        "not_reached" => expectations.count { |e| e["execution_status"] == "not_reached" },
        "unknown" => expectations.count { |e| e["execution_status"] == "unknown" }
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "framework" => "minitest",
        "revision" => revision,
        "extractor_sha256" => extractor_digest,
        "spec_path" => source_reference(abs_test),
        "source_digest" => source_digest,
        "suite_context" => { "setup_methods" => v.setup_methods },
        "counts" => counts,
        "runtime_probe" => {
          "exit_code" => st&.exitstatus,
          "timed_out" => runtime_timed_out,
          "passed" => !runtime_timed_out && st&.success? == true,
          "observer_complete" => observer_complete,
          "trace_digest" => trace_digest,
          "trace_payload" => trace_payload,
          "runtime_environment" => runtime_environment,
          "runtime_environment_status" => runtime_environment_status,
          "source_digest_after_runtime" => source_digest_after,
          "observation_status" => source_unchanged ? "source_unchanged" : "source_changed_during_observation",
          "stderr_first_line" => stderr.lines.first.to_s.strip,
          "stderr_last_lines" => stderr.lines.last(4).join.strip,
          "summary" => stdout.lines.find { |l| l.include?("runs,") }.to_s.strip
        },
        "expectations" => expectations
      }
    end

    def enclosing_gemfile(test_path, repo_root)
      current = File.dirname(File.expand_path(test_path))
      boundary = File.expand_path(repo_root)
      loop do
        gemfile = File.join(current, "Gemfile")
        return gemfile if File.file?(gemfile)
        return nil if current == boundary || !current.start_with?("#{boundary}#{File::SEPARATOR}")

        parent = File.dirname(current)
        return nil if parent == current

        current = parent
      end
    end

    def minitest_runtime_environment_binding(test_path:, repo_root:)
      gemfile = enclosing_gemfile(test_path, repo_root)
      lockfile = gemfile && "#{gemfile}.lock"
      digest_if_file = lambda do |path|
        path && File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil
      end
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_patchlevel" => RUBY_PATCHLEVEL,
        "ruby_description" => RUBY_DESCRIPTION,
        "ruby_executable_sha256" => digest_if_file.call(RbConfig.ruby),
        "observer_source_sha256" => Digest::SHA256.hexdigest(MINITEST_OBSERVER_SOURCE),
        "gemfile_sha256" => digest_if_file.call(gemfile),
        "gemfile_lock_sha256" => digest_if_file.call(lockfile)
      }
    end

    def rspec_runtime_environment_binding(ruby_executable:, gemfile:)
      lockfile = "#{gemfile}.lock"
      digest_if_file = lambda do |path|
        path && File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil
      end
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_patchlevel" => RUBY_PATCHLEVEL,
        "ruby_description" => RUBY_DESCRIPTION,
        "ruby_executable_sha256" => digest_if_file.call(ruby_executable),
        "observer_source_sha256" => Digest::SHA256.hexdigest(RSPEC_OBSERVER_SOURCE),
        "gemfile_sha256" => digest_if_file.call(gemfile),
        "gemfile_lock_sha256" => digest_if_file.call(lockfile),
        "locked_rspec_core_version" => locked_rspec_core_version(lockfile)
      }
    end

    def locked_rspec_core_version(lockfile)
      return nil unless File.file?(lockfile)

      versions = File.foreach(lockfile, encoding: "utf-8").filter_map do |line|
        match = line.match(/^    rspec-core \(([^)]+)\)$/)
        match && match[1]
      end.uniq
      versions.one? ? versions.first : nil
    rescue EncodingError, IOError, SystemCallError
      nil
    end

    class ExtendedRSpecVisitor < Prism::Visitor
      attr_reader :suite_context, :expectations

      def initialize(spec_path, source_digest, revision, input_types_and_units: {})
        super()
        @spec_path = spec_path
        @source_digest = source_digest
        @revision = revision
        @input_types_and_units = input_types_and_units
        @suite_context = {
          "lets" => [],
          "subjects" => [],
          "before_hooks" => [],
          "shared_examples_defined" => [],
          "shared_examples_included" => []
        }
        @expectations = []
        @example_counter = 0
        @scope_stack = []
        @shared_example_includes = Hash.new { |h, k| h[k] = [] }
        @expectation_shared_names = {}
      end

      def resolve_shared_example_setup!
        @expectations.each do |exp|
          shared = @expectation_shared_names[exp["expectation_id"]]
          next unless shared

          host_setups = @shared_example_includes[shared]
          next if host_setups.empty?

          exp["setup"] = dedupe_setup_entries(host_setups.flatten(2) + Array(exp["setup"]))
        end
      end

      def visit_call_node(node)
        case node.name
        when :describe, :context
          if node.block
            with_new_scope(kind: node.name.to_s, name: nil, shared_name: nil) do
              node.block.accept(self)
            end
            return
          end
        when :let, :let!
          arg = node.arguments&.arguments&.first
          name = arg.is_a?(Prism::SymbolNode) ? arg.unescaped : arg&.location&.slice
          entry = {
            "kind" => node.name.to_s,
            "name" => name,
            "line" => node.location.start_line,
            "excerpt" => node.location.slice.lines.first.to_s.strip[0, 120]
          }
          @suite_context["lets"] << entry
          current_scope_setup << entry if @scope_stack.any?
        when :subject, :subject!
          arg = node.arguments&.arguments&.first
          name = arg.is_a?(Prism::SymbolNode) ? arg.unescaped : "subject"
          entry = {
            "kind" => node.name.to_s,
            "name" => name,
            "line" => node.location.start_line,
            "excerpt" => node.location.slice.lines.first.to_s.strip[0, 120]
          }
          @suite_context["subjects"] << entry
          current_scope_setup << entry if @scope_stack.any?
        when :before
          entry = {
            "kind" => "before",
            "line" => node.location.start_line,
            "excerpt" => node.location.slice.lines.first.to_s.strip[0, 120]
          }
          @suite_context["before_hooks"] << entry
          current_scope_setup << entry if @scope_stack.any?
        when :shared_examples, :shared_examples_for
          name = shared_example_name(node)
          @suite_context["shared_examples_defined"] << name
          if node.block
            with_new_scope(kind: node.name.to_s, name: name, shared_name: name) do
              node.block.accept(self)
            end
            return
          end
        when :include_examples, :it_behaves_like
          name = shared_example_name(node)
          @suite_context["shared_examples_included"] << name
          @shared_example_includes[name] << @scope_stack.map { |scope| scope[:setup] }
        when :it, :specify, :example
          if node.block
            @example_counter += 1
            ex_line = node.location.start_line
            ex_id = "#{RSpecExpectationExtractor.source_identity(@spec_path)}:L#{ex_line}:ex#{@example_counter}"
            desc_arg = node.arguments&.arguments&.first
            desc = desc_arg.is_a?(Prism::StringNode) ? desc_arg.unescaped : ex_id
            before_count = @expectations.length
            extract_example_expectations(node.block, ex_id, desc, ex_line)
            shared_name = @scope_stack.reverse.map { |scope| scope[:shared_name] }.compact.first
            if shared_name
              @expectations[before_count..].each do |exp|
                @expectation_shared_names[exp["expectation_id"]] = shared_name
              end
            end
            return
          end
        end
        super
      end

      private

      def shared_example_name(node)
        arg = node.arguments&.arguments&.first
        arg.is_a?(Prism::StringNode) ? arg.unescaped : arg&.location&.slice
      end

      def with_new_scope(kind:, name:, shared_name:)
        @scope_stack << { kind: kind, name: name, shared_name: shared_name, setup: [] }
        yield
      ensure
        @scope_stack.pop
      end

      def current_scope_setup
        @scope_stack.last[:setup]
      end

      def current_setup_snapshot
        @scope_stack.flat_map { |scope| scope[:setup] }.map(&:dup)
      end

      def dedupe_setup_entries(entries)
        seen = {}
        entries.each_with_object([]) do |entry, out|
          key = [entry["kind"], entry["name"], entry["line"], entry["excerpt"]]
          next if seen[key]

          seen[key] = true
          out << entry.dup
        end
      end

      def extract_example_expectations(block_node, ex_id, desc, ex_line)
        seq = 0
        mocks = []
        preconditions = []
        setup_snapshot = dedupe_setup_entries(
          current_setup_snapshot + RSpecExpectationExtractor.local_setup_entries(block_node)
        )
        finder = Class.new(Prism::Visitor) do
          define_method(:initialize) { |cb| super(); @cb = cb }
          define_method(:visit_call_node) do |n|
            if RSpecExpectationExtractor::RSPEC_EXTENDED_MOCK_CALL_NAMES.include?(n.name)
              mocks << RSpecExpectationExtractor.mock_call_record(n)
              preconditions << RSpecExpectationExtractor.mock_dependency_precondition(n.name.to_s, n.location.start_line)
            end
            if %i[to not_to to_not].include?(n.name) && n.receiver.is_a?(Prism::CallNode) && n.receiver.name == :expect
              @cb.call(n)
              return
            end
            super(n)
          end
        end.new(lambda { |to_node|
          seq += 1
          prefix = RSpecExpectationExtractor.scenario_prefix_entries(block_node, to_node.location.start_line)
          @expectations << build_extended_expectation(
            to_node, ex_id, desc, ex_line, seq,
            setup: setup_snapshot, mocks: mocks, preconditions: preconditions, scenario_prefix: prefix
          )
        })
        before_count = @expectations.length
        block_node.accept(finder)
        @expectations[before_count..].each do |exp|
          exp["stubs_and_mocks"] = mocks.map(&:dup)
          exp["preconditions"] = preconditions.dup
        end
      end

      def build_extended_expectation(to_node, ex_id, desc, ex_line, seq, setup:, mocks:, preconditions:, scenario_prefix: [])
        expect_node = to_node.receiver
        is_block_expect = !expect_node.block.nil?
        polarity = to_node.name == :to ? "to" : "not_to"
        matcher_node = to_node.arguments&.arguments&.first
        matcher_info = parse_extended_matcher(matcher_node, polarity)
        target_expr = is_block_expect ? nil : expect_node.arguments&.arguments&.first
        operation = if is_block_expect
                      { "raw" => expect_node.block.location.slice }
                    else
                      RSpecExpectationExtractor.extract_operation(target_expr)
                    end

        {
          "example_id" => ex_id,
          "example_description" => desc,
          "example_line" => ex_line,
          "expectation_id" => "#{ex_id}:exp#{seq}",
          "sequence_index_in_example" => seq,
          "revision" => @revision,
          "source_location" => { "file" => RSpecExpectationExtractor.source_reference(@spec_path), "line" => to_node.message_loc.start_line },
          "source_digest" => @source_digest,
          "setup" => setup.map(&:dup),
          "scenario_prefix" => Array(scenario_prefix).map(&:dup),
          "input_types_and_units" => @input_types_and_units,
          "operation" => operation,
          "sample_eligible" => matcher_node.is_a?(Prism::CallNode) &&
            RSpecExpectationExtractor.sample_eligible?(target_expr, matcher_node.arguments&.arguments&.first),
          "matcher" => matcher_info["matcher"],
          "expected_value" => matcher_info["expected_value"],
          "expected_message" => matcher_info["expected_message"],
          "expected_members" => matcher_info["expected_members"],
          "state_and_side_effects" => { "stateful_block" => is_block_expect, "preserves_sequential_state" => true },
          "preconditions" => preconditions.dup,
          "stubs_and_mocks" => mocks.map(&:dup),
          "extraction_status" => matcher_info["extraction_status"],
          "unsupported_reason" => matcher_info["unsupported_reason"]
        }
      end

      def satisfy_boolean_equality(node)
        return [false, nil] unless node.is_a?(Prism::CallNode) && node.name == :satisfy &&
                                  node.block.is_a?(Prism::BlockNode) &&
                                  node.block.body.is_a?(Prism::StatementsNode) && node.block.body.body.one?

        parameters = node.block.parameters&.parameters
        return [false, nil] unless parameters && parameters.requireds.one? && parameters.optionals.empty? &&
                                  parameters.rest.nil? && parameters.posts.empty? && parameters.keywords.empty? &&
                                  parameters.keyword_rest.nil? && parameters.block.nil?

        expression = node.block.body.body.first
        return [false, nil] unless expression.is_a?(Prism::CallNode) && %i[== !=].include?(expression.name) &&
                                  expression.arguments&.arguments&.one?

        variable = parameters.requireds.first.name
        rhs = expression.arguments.arguments.first
        if expression.receiver.is_a?(Prism::LocalVariableReadNode) && expression.receiver.name == variable
          literal_node = rhs
          direct = true
        elsif rhs.is_a?(Prism::LocalVariableReadNode) && rhs.name == variable
          literal_node = expression.receiver
          direct = true
        else
          direct = false
        end
        return [false, nil] unless direct

        literal_ok, literal = RSpecExpectationExtractor.extract_literal(literal_node)
        return [false, nil] unless literal_ok && [true, false].include?(literal)

        [true, expression.name == :== ? literal : !literal]
      end

      def parse_extended_matcher(node, polarity)
        return { "matcher" => { "polarity" => polarity, "name" => "unknown", "supported" => false }, "expected_value" => nil, "extraction_status" => "unsupported_matcher", "unsupported_reason" => "non_call_matcher" } unless node.is_a?(Prism::CallNode)

        if RSpecExpectationExtractor.compound_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_compound(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_matcher",
            "unsupported_reason" => ok ? nil : "compound matcher contains an unsupported or non-literal side"
          }
        end

        if RSpecExpectationExtractor.predicate_matcher?(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => true },
            "expected_value" => true,
            "extraction_status" => "extracted",
            "unsupported_reason" => nil
          }
        end

        if RSpecExpectationExtractor.all_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_all(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "all", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_matcher",
            "unsupported_reason" => ok ? nil : "all matcher contains an unsupported or non-literal inner matcher"
          }
        end

        if RSpecExpectationExtractor.between_matcher?(node) || RSpecExpectationExtractor.between_exclusive_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_between(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "be_between", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.respond_to_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_respond_to(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "respond_to", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.cover_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_literal(node.arguments.arguments.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "cover", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.frozen_matcher?(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "be_frozen", "supported" => true },
            "expected_value" => true,
            "extraction_status" => "extracted",
            "unsupported_reason" => nil
          }
        end

        if RSpecExpectationExtractor.have_key_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_have_key(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "have_key", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.have_value_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_have_value(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "have_value", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.within_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_within(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "be_within", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.percent_within_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_percent_within(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "be_within", "modifier" => "percent_of", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.yield_control_matcher?(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "yield_control", "supported" => true },
            "expected_value" => true,
            "extraction_status" => "extracted",
            "unsupported_reason" => nil
          }
        end

        if RSpecExpectationExtractor.yield_count_matcher?(node)
          ok, value, modifier = RSpecExpectationExtractor.extract_yield_count(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "yield_control", "modifier" => modifier, "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.yield_with_no_args_matcher?(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "yield_with_no_args", "supported" => true },
            "expected_value" => [],
            "extraction_status" => "extracted",
            "unsupported_reason" => nil
          }
        end

        if RSpecExpectationExtractor.yield_with_args_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_yield_with_args(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "yield_with_args", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.output_stdout_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_output_stdout(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "to_stdout", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.output_stderr_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_output_stderr(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "to_stderr", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.order_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_literal(node.arguments.arguments.first)
          op = node.name.to_s
          return {
            "matcher" => { "polarity" => polarity, "name" => op, "operator" => op, "supported" => true },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.equality_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_literal(node.arguments.arguments.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "==", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        if RSpecExpectationExtractor.exist_matcher?(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "exist", "supported" => true },
            "expected_value" => true,
            "extraction_status" => "extracted",
            "unsupported_reason" => nil
          }
        end

        # Handle chained `change { ... }.by(n)` or `change { ... }.from(a).to(b)`
        if RSpecExpectationExtractor.change_by_matcher?(node)
          ok, delta = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "change", "modifier" => "by", "delta" => delta, "supported" => ok },
            "expected_value" => delta,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end
        if RSpecExpectationExtractor.change_from_to_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_change_from_to(node)
          return {
            "matcher" => { "polarity" => polarity, "name" => "change", "modifier" => "from_to", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end
        if RSpecExpectationExtractor.change_at_least_matcher?(node)
          ok, delta = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "change", "modifier" => "by_at_least", "supported" => ok },
            "expected_value" => delta,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end
        if RSpecExpectationExtractor.change_at_most_matcher?(node)
          ok, delta = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "change", "modifier" => "by_at_most", "supported" => ok },
            "expected_value" => delta,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end
        if RSpecExpectationExtractor.change_to_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "change", "modifier" => "to", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end
        if RSpecExpectationExtractor.change_from_matcher?(node)
          ok, value = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          return {
            "matcher" => { "polarity" => polarity, "name" => "change", "modifier" => "from", "supported" => ok },
            "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_expected_expression",
            "unsupported_reason" => ok ? nil : "non_literal_expected"
          }
        end

        case node.name
        when :satisfy
          ok, value = satisfy_boolean_equality(node)
          matcher = { "polarity" => polarity, "name" => (ok ? "eq" : "satisfy"),
                      "supported" => ok, "source_name" => "satisfy" }
          matcher["predicate_source"] = node.block.location.slice if ok && node.block
          { "matcher" => matcher, "expected_value" => value,
            "extraction_status" => ok ? "extracted" : "unsupported_matcher",
            "unsupported_reason" => ok ? nil : "satisfy requires a single block parameter compared directly with true or false" }
        when :change
          { "matcher" => { "polarity" => polarity, "name" => "change", "supported" => true }, "expected_value" => nil, "extraction_status" => "extracted", "unsupported_reason" => nil }
        when :raise_error
          ok, err_name, message = RSpecExpectationExtractor.extract_raise_error(node)
          { "matcher" => { "polarity" => polarity, "name" => "raise_error", "supported" => ok }, "expected_value" => err_name, "expected_message" => message, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :throw_symbol
          ok, val = RSpecExpectationExtractor.throw_symbol_matcher?(node) ? RSpecExpectationExtractor.extract_literal(node.arguments.arguments.first) : [false, nil]
          ok &&= val.is_a?(Hash) && val["type"] == "symbol"
          { "matcher" => { "polarity" => polarity, "name" => "throw_symbol", "supported" => ok }, "expected_value" => (ok ? val : nil), "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :be_truthy, :be_falsey, :be_falsy
          { "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "truthiness_semantics" => "ruby_truthiness_not_strict_bool", "supported" => true }, "expected_value" => (node.name == :be_truthy), "extraction_status" => "extracted", "unsupported_reason" => nil }
        when :be_nil
          { "matcher" => { "polarity" => polarity, "name" => "be_nil", "supported" => true }, "expected_value" => nil, "extraction_status" => "extracted", "unsupported_reason" => nil }
        when :eq, :be, :eql
          ok, val = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          { "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => ok }, "expected_value" => val, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :equal
          ok, val = RSpecExpectationExtractor.extract_literal(node.arguments&.arguments&.first)
          ok &&= RSpecExpectationExtractor.identity_literal?(val)
          { "matcher" => { "polarity" => polarity, "name" => "equal", "supported" => ok }, "expected_value" => val, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "identity is only inferred for immediate literal values") }
        when :include, :a_collection_including, :a_hash_including, :a_string_including
          ok, members = RSpecExpectationExtractor.extract_include_members(node)
          val = ok && members.size == 1 ? members.first : members
          { "matcher" => { "polarity" => polarity, "name" => "include", "source_name" => node.name.to_s, "supported" => ok }, "expected_value" => val, "expected_members" => (ok ? members : nil), "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :start_with, :end_with
          args = node.arguments&.arguments || []
          ok, val = RSpecExpectationExtractor.extract_prefix_expected_args(args)
          { "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => ok }, "expected_value" => val, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :be_empty
          { "matcher" => { "polarity" => polarity, "name" => "be_empty", "supported" => true }, "expected_value" => true, "extraction_status" => "extracted", "unsupported_reason" => nil }
        when :match
          ok, val = RSpecExpectationExtractor.extract_match_expected(node.arguments&.arguments&.first)
          { "matcher" => { "polarity" => polarity, "name" => "match", "supported" => ok }, "expected_value" => val, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :contain_exactly, :match_array, :containing_exactly, :a_collection_containing_exactly
          ok, val = RSpecExpectationExtractor.extract_collection_members(node)
          { "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => ok }, "expected_value" => val, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :have_attributes
          args = node.arguments&.arguments || []
          ok, val = args.one? ? RSpecExpectationExtractor.extract_include_hash(args.first) : [false, nil]
          { "matcher" => { "polarity" => polarity, "name" => "have_attributes", "supported" => ok }, "expected_value" => val, "expected_members" => (ok ? val["entries"] : nil), "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_literal_expected") }
        when :be_a, :be_an, :be_kind_of, :be_instance_of, :be_a_kind_of, :be_an_instance_of, :a_kind_of, :an_instance_of
          ok, val = RSpecExpectationExtractor.extract_class_name(node.arguments&.arguments&.first)
          { "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => ok }, "expected_value" => val, "extraction_status" => (ok ? "extracted" : "unsupported_expected_expression"), "unsupported_reason" => (ok ? nil : "non_constant_class") }
        else
          { "matcher" => { "polarity" => polarity, "name" => node.name.to_s, "supported" => false }, "expected_value" => nil, "extraction_status" => "unsupported_matcher", "unsupported_reason" => "unsupported matcher #{node.name}" }
        end
      end
    end

    class MinitestVisitor < Prism::Visitor
      attr_reader :setup_methods, :expectations, :expectation_classes


      def initialize(test_path, source_digest, revision, input_types_and_units: {}, program: nil)
        super()
        @test_path = test_path
        @source_digest = source_digest
        @revision = revision
        @input_types_and_units = input_types_and_units
        @program = program
        @static_constant_assignments = collect_static_constant_assignments(program)
        @setup_methods = []
        @expectations = []
        @expectation_classes = {}
        @current_class = nil
        @inside_test = false
        @method_depth = 0
        @script_seq = 0
        @current_spec_example = nil
        @spec_example_seq = 0
      end

      def collect_static_constant_assignments(program)
        assignments = Hash.new { |hash, key| hash[key] = [] }
        return assignments unless program

        visitor = Class.new(Prism::Visitor) do
          define_method(:initialize) do |rows|
            @rows = rows
            @scope = nil
          end
          define_method(:visit_class_node) do |node|
            previous = @scope
            raw_name = node.constant_path&.location&.slice.to_s
            declared = raw_name.sub(/\A::/, "")
            @scope = if raw_name.start_with?("::") || previous.nil? || declared.start_with?("#{previous}::")
              declared
            elsif declared == previous
              declared
            else
              [previous, declared].reject(&:empty?).join("::")
            end
            super(node)
          ensure
            @scope = previous
          end
          define_method(:visit_module_node) do |node|
            previous = @scope
            raw_name = node.constant_path&.location&.slice.to_s
            declared = raw_name.sub(/\A::/, "")
            @scope = if raw_name.start_with?("::") || previous.nil? || declared.start_with?("#{previous}::") || declared == previous
              declared
            else
              [previous, declared].reject(&:empty?).join("::")
            end
            super(node)
          ensure
            @scope = previous
          end
          define_method(:visit_constant_write_node) do |node|
            @rows[[@scope, node.name.to_s]] << node.value
            super(node)
          end
        end.new(assignments)
        program.accept(visitor)
        assignments
      end

      def static_minitest_class_name(node, seen = [])
        return RSpecExpectationExtractor.extract_class_name(node) unless node.is_a?(Prism::ConstantReadNode)

        name = node.name.to_s
        scopes = if @current_class
          parts = @current_class.split("::")
          (parts.length).downto(1).map { |length| parts.first(length).join("::") } + [nil]
        else
          [nil]
        end
        assignments = scopes.lazy.map { |scope| @static_constant_assignments.fetch([scope, name], []) }
                            .find { |rows| !rows.empty? } || []
        return [true, name] if assignments.empty?
        return [false, node.location.slice] unless assignments.one? && !seen.include?(name)

        static_minitest_class_name(assignments.first, seen + [name])
      end

      def visit_call_node(node)
        if node.name == :it && node.receiver.nil? && node.block
          previous_example = @current_spec_example
          previous_inside_test = @inside_test
          @spec_example_seq += 1
          description_node = node.arguments&.arguments&.first
          ok_description, description = RSpecExpectationExtractor.extract_literal(description_node)
          @current_spec_example = {
            "example_id" => "#{RSpecExpectationExtractor.source_identity(@test_path)}:L#{node.location.start_line}:spec#{@spec_example_seq}",
            "description" => (ok_description && description.is_a?(String) ? description : "Minitest::Spec example at line #{node.location.start_line}"),
            "line" => node.location.start_line
          }
          @inside_test = true
          begin
            return super
          ensure
            @current_spec_example = previous_example
            @inside_test = previous_inside_test
          end
        end

        if @current_spec_example && RSpecExpectationExtractor.minitest_spec_expectation_call?(node)
          record_minitest_spec_expectation(node)
        elsif @current_spec_example && RSpecExpectationExtractor.minitest_assertion_name?(node.name) && node.receiver.nil?
          record_minitest_spec_bare_assertion(node)
        end
        if !@inside_test && (RSpecExpectationExtractor.minitest_assertion_name?(node.name) || node.name == :expect_response) && node.receiver.nil?
          record_script_assertion(node)
        end
        super
      end

      def record_minitest_spec_expectation(node)
        actual_node = node.receiver.arguments&.arguments&.first
        args = node.arguments&.arguments || []
        expected_ok, expected_value = args.one? ? RSpecExpectationExtractor.extract_literal(args.first) : [false, nil]
        class_ok, class_name = args.one? ? static_minitest_class_name(args.first) : [false, nil]
        regexp_ok, regexp_value = args.one? ? RSpecExpectationExtractor.extract_regexp(args.first) : [false, nil]
        output_ok = node.name == :must_output && node.receiver.block.is_a?(Prism::BlockNode) && args.length <= 2 &&
          args.all? { |arg| arg.is_a?(Prism::NilNode) || arg.is_a?(Prism::StringNode) || arg.is_a?(Prism::RegularExpressionNode) }
        output_expectations = args.map do |arg|
          if arg.is_a?(Prism::RegularExpressionNode)
            { "type" => "regexp", "pattern" => arg.location.slice }
          else
            RSpecExpectationExtractor.extract_literal(arg).last
          end
        end
        pattern_expectation = %i[must_pattern_match wont_pattern_match].include?(node.name) ? extract_minitest_pattern_expectation(node.receiver.block) : nil
        numeric_expected = args.first && RSpecExpectationExtractor.extract_literal(args.first)
        numeric_tolerance = args.length > 1 && RSpecExpectationExtractor.extract_literal(args[1])
        path_ok, path_value = RSpecExpectationExtractor.extract_literal(actual_node)
        supported = case node.name
                    when :must_equal, :wont_equal then expected_ok && args.one?
                    when :must_be_empty, :wont_be_empty, :must_be_nil, :wont_be_nil then args.empty?
                    when :must_include, :wont_include then expected_ok && args.one?
                    when :must_be_kind_of, :wont_be_kind_of, :must_be_instance_of, :wont_be_instance_of
                      class_ok && args.one?
                    when :must_match, :wont_match then regexp_ok && args.one?
                    when :must_respond_to, :wont_respond_to
                      expected_ok && expected_value.is_a?(Hash) && expected_value["type"] == "symbol" && args.one?
                    when :must_be, :wont_be
                      args.first.is_a?(Prism::SymbolNode) &&
                        ((args.length == 2 && RSpecExpectationExtractor::MINITEST_COMPARISONS.include?(args.first.unescaped.to_s) &&
                          RSpecExpectationExtractor.extract_literal(args.last).first) ||
                         (args.one? && RSpecExpectationExtractor::MINITEST_PREDICATE_OPERATORS.include?(args.first.unescaped.to_s)))
                    when :must_raise
                      node.receiver.block.is_a?(Prism::BlockNode) && args.one? && class_ok
                    when :must_throw
                      node.receiver.block.is_a?(Prism::BlockNode) && args.one? && expected_ok &&
                        expected_value.is_a?(Hash) && expected_value["type"] == "symbol"
                    when :must_be_silent then node.receiver.block.is_a?(Prism::BlockNode) && args.empty?
                    when :must_output then output_ok
                    when :must_pattern_match, :wont_pattern_match then !pattern_expectation.nil?
                    when :must_be_same_as, :wont_be_same_as then expected_ok && args.one?
                    when :path_must_exist, :path_wont_exist then path_ok && path_value.is_a?(String) && args.empty?
                    when :must_be_close_to, :wont_be_close_to, :must_be_within_delta, :wont_be_within_delta, :must_be_within_epsilon, :wont_be_within_epsilon
                      args.length.between?(1, 2) && numeric_expected&.first && numeric_expected.last.is_a?(Numeric) &&
                        (args.length == 1 || (numeric_tolerance&.first && numeric_tolerance.last.is_a?(Numeric)))
                    else false
                    end
        expected_value = true if %i[must_be_empty wont_be_empty].include?(node.name) && args.empty?
        expected_value = nil if %i[must_be_nil wont_be_nil].include?(node.name) && args.empty?
        expected_value = class_name if %i[must_be_kind_of wont_be_kind_of must_be_instance_of wont_be_instance_of].include?(node.name) && class_ok
        expected_value = regexp_value if %i[must_match wont_match].include?(node.name) && regexp_ok
        expected_value = RSpecExpectationExtractor.extract_literal(args.last).last if %i[must_be wont_be].include?(node.name) && args.length == 2
        expected_value = true if %i[must_be wont_be].include?(node.name) && args.one? && args.first.is_a?(Prism::SymbolNode) && RSpecExpectationExtractor::MINITEST_PREDICATE_OPERATORS.include?(args.first.unescaped.to_s)
        expected_value = class_name if node.name == :must_raise && class_ok
        expected_value = true if node.name == :must_be_silent && args.empty?
        expected_value = { "stdout" => output_expectations.fetch(0, nil), "stderr" => output_expectations.fetch(1, nil) } if output_ok
        expected_value = pattern_expectation if pattern_expectation
        expected_value = { "comparison" => "identity", "value" => expected_value } if %i[must_be_same_as wont_be_same_as].include?(node.name) && expected_ok
        expected_value = { "comparison" => "path_exists", "path" => path_value, "exists" => node.name == :path_must_exist } if %i[path_must_exist path_wont_exist].include?(node.name) && path_ok
        if %i[must_be_close_to wont_be_close_to must_be_within_delta wont_be_within_delta must_be_within_epsilon wont_be_within_epsilon].include?(node.name) && numeric_expected&.first
          tolerance = args.length == 1 ? 0.001 : numeric_tolerance&.last
          expected_value = {
            "comparison" => (node.name.to_s.end_with?("within_epsilon") ? "relative_delta" : "absolute_delta"),
            "value" => numeric_expected.last,
            "tolerance" => tolerance
          }
        end
        @spec_example_seq += 1
        expectation_id = "#{@current_spec_example.fetch('example_id')}:exp#{@spec_example_seq}"
        expectation = {
          "example_id" => @current_spec_example.fetch("example_id"),
          "example_description" => @current_spec_example.fetch("description"),
          "expectation_id" => expectation_id,
          "sequence_index_in_example" => @spec_example_seq,
          "revision" => @revision,
          "source_location" => { "file" => RSpecExpectationExtractor.source_reference(@test_path), "line" => node.location.start_line },
          "source_digest" => @source_digest,
          "setup" => [],
          "scenario_prefix" => RSpecExpectationExtractor.scenario_prefix_entries(node, node.location.start_line),
          "input_types_and_units" => @input_types_and_units,
          "operation" => if %i[must_raise must_throw must_be_silent must_output must_pattern_match wont_pattern_match].include?(node.name) && node.receiver.block
                           { "kind" => "block", "source" => node.receiver.block.location.slice }
                         else
                           RSpecExpectationExtractor.extract_operation(actual_node)
                         end,
          "sample_eligible" => false,
          "matcher" => {
            "framework" => "minitest_spec",
            "polarity" => (node.name.to_s.start_with?("wont_") || node.name == :path_wont_exist ? "not_to" : "to"),
            "name" => node.name.to_s,
            "supported" => supported
          }.merge((%i[must_be wont_be].include?(node.name) && args.first.is_a?(Prism::SymbolNode)) ? { "operator" => args.first.unescaped.to_s } : {}),
          "expected_value" => expected_value,
          "state_and_side_effects" => { "stateful_block" => !node.block.nil?, "preserves_sequential_state" => true },
          "preconditions" => [],
          "stubs_and_mocks" => [],
          "extraction_status" => if supported
                                    "extracted"
                                  elsif %i[must_equal wont_equal must_include wont_include must_be_kind_of wont_be_kind_of must_be_instance_of wont_be_instance_of must_match wont_match must_respond_to wont_respond_to must_be wont_be must_raise must_throw must_be_silent must_output must_pattern_match wont_pattern_match must_be_same_as wont_be_same_as must_be_close_to wont_be_close_to must_be_within_delta wont_be_within_delta must_be_within_epsilon wont_be_within_epsilon path_must_exist path_wont_exist].include?(node.name)
                                    "unsupported_expected_expression"
                                  else
                                    "unsupported_matcher"
                                  end,
          "unsupported_reason" => if supported
                                    nil
                                  elsif %i[must_equal wont_equal must_include wont_include must_be_kind_of wont_be_kind_of must_be_instance_of wont_be_instance_of must_match wont_match must_respond_to wont_respond_to must_be wont_be must_raise must_throw must_be_silent must_output must_pattern_match wont_pattern_match must_be_same_as wont_be_same_as must_be_close_to wont_be_close_to must_be_within_delta wont_be_within_delta must_be_within_epsilon wont_be_within_epsilon path_must_exist path_wont_exist].include?(node.name)
                                    "expected statically supported matcher arguments"
                                  else
                                    "unsupported Minitest::Spec expectation #{node.name}"
                                  end
        }
        @expectations << expectation
        @expectation_classes[expectation_id] = nil
      end

      def extract_minitest_pattern_expectation(block)
        return unless block.is_a?(Prism::BlockNode)

        body = block.body
        return unless body.is_a?(Prism::StatementsNode) && body.body.one?

        match = body.body.first
        return unless match.is_a?(Prism::MatchRequiredNode) && simple_minitest_pattern?(match.pattern)

        subject_ok, subject = RSpecExpectationExtractor.extract_literal(match.value)
        return unless subject_ok

        { "kind" => "ruby_pattern", "pattern" => match.pattern.location.slice, "subject" => subject }
      end

      def simple_minitest_pattern?(node)
        case node
        when Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode,
             Prism::TrueNode, Prism::FalseNode, Prism::NilNode, Prism::ConstantReadNode, Prism::ConstantPathNode
          true
        when Prism::ArrayPatternNode
          simple_minitest_array_rest?(node.rest) &&
            (node.requireds + node.posts).all? { |child| simple_minitest_pattern?(child) }
        when Prism::LocalVariableTargetNode
          true
        when Prism::HashPatternNode
          simple_minitest_hash_rest?(node.rest) && node.elements.all? do |element|
            element.is_a?(Prism::AssocNode) &&
              (element.key.is_a?(Prism::SymbolNode) || element.key.is_a?(Prism::StringNode)) &&
              simple_minitest_pattern?(element.value)
          end
        else
          false
        end
      end

      def simple_minitest_array_rest?(node)
        node.nil? || (node.is_a?(Prism::SplatNode) &&
          (node.expression.nil? || node.expression.is_a?(Prism::LocalVariableTargetNode)))
      end

      def simple_minitest_hash_rest?(node)
        node.nil? || node.is_a?(Prism::NoKeywordsParameterNode) || (node.is_a?(Prism::AssocSplatNode) &&
          (node.value.nil? || node.value.is_a?(Prism::NilNode) || node.value.is_a?(Prism::LocalVariableTargetNode)))
      end

      def record_minitest_spec_bare_assertion(node)
        record_script_assertion(node)
        expectation = @expectations.last
        old_id = expectation.fetch("expectation_id")
        new_id = "#{@current_spec_example.fetch('example_id')}:exp#{expectation.fetch('sequence_index_in_example')}"
        expectation["example_id"] = @current_spec_example.fetch("example_id")
        expectation["example_description"] = @current_spec_example.fetch("description")
        expectation["expectation_id"] = new_id
        expectation["scenario_prefix"] = []
        expectation.fetch("matcher")["framework"] = "minitest_spec"
        @expectation_classes.delete(old_id)
        @expectation_classes[new_id] = nil
      end

      def visit_unless_node(node)
        record_unless_check(node) if @method_depth.zero? && !@inside_test
        super
      end

      def record_unless_check(node)
        RSpecExpectationExtractor.unless_predicate_checks(node.predicate).each do |check|
          @script_seq += 1
          ex_id = "#{RSpecExpectationExtractor.source_identity(@test_path)}:script"
          expectation = {
            "example_id" => ex_id,
            "example_description" => "script",
            "expectation_id" => "#{ex_id}:exp#{@script_seq}",
            "sequence_index_in_example" => @script_seq,
            "revision" => @revision,
            "source_location" => { "file" => RSpecExpectationExtractor.source_reference(@test_path), "line" => node.location.start_line },
            "source_digest" => @source_digest,
            "setup" => [],
            "scenario_prefix" => RSpecExpectationExtractor.scenario_prefix_entries(@program, node.location.start_line),
            "input_types_and_units" => @input_types_and_units,
            "operation" => check["operation"],
            "sample_eligible" => false,
            "matcher" => { "polarity" => "to", "name" => check["matcher"], "supported" => true },
            "expected_value" => check["expected"],
            "state_and_side_effects" => { "stateful_block" => false, "preserves_sequential_state" => true },
            "preconditions" => [],
            "stubs_and_mocks" => [],
            "extraction_status" => "extracted",
            "unsupported_reason" => nil
          }
          @expectations << expectation
          @expectation_classes[expectation["expectation_id"]] = nil
        end
      end

      def record_script_assertion(call_node)
        @script_seq += 1
        args = call_node.arguments ? call_node.arguments.arguments : []
        comparison = %i[assert_operator refute_operator].include?(call_node.name)
        predicate = %i[assert_predicate refute_predicate].include?(call_node.name)
        operator = args[1].unescaped if comparison && args[1].is_a?(Prism::SymbolNode)
        operator = args[1].unescaped if predicate && args[1].is_a?(Prism::SymbolNode)
        class_check = %i[assert_kind_of refute_kind_of assert_instance_of refute_instance_of].include?(call_node.name)
        match_check = %i[assert_match refute_match].include?(call_node.name)
        output_check = %i[assert_output assert_silent].include?(call_node.name)
        output_args_ok = if call_node.name == :assert_silent
                          args.empty? && call_node.block
                        elsif call_node.name == :assert_output
                          call_node.block && args.length <= 2 && args.all? do |arg|
                            arg.is_a?(Prism::NilNode) || arg.is_a?(Prism::StringNode) ||
                              (arg.is_a?(Prism::RegularExpressionNode) && RSpecExpectationExtractor.extract_regexp(arg).first)
                          end
                        else
                          false
                        end
        supported = MINITEST_ASSERTION_NAMES.include?(call_node.name) &&
                    (!comparison || (MINITEST_COMPARISONS.include?(operator) && args.length.between?(3, 4))) &&
                    (!predicate || (MINITEST_PREDICATE_OPERATORS.include?(operator) && args.length.between?(2, 3))) &&
                    (!output_check || !!output_args_ok)
        supported &&= static_minitest_class_name(args[0]).first if class_check
        supported &&= RSpecExpectationExtractor.extract_regexp(args[0]).first if match_check
        pattern_expectation = %i[assert_pattern refute_pattern].include?(call_node.name) ? extract_minitest_pattern_expectation(call_node.block) : nil
        expected_arguments_supported = if %i[assert_pattern refute_pattern].include?(call_node.name)
          args.empty? && !pattern_expectation.nil?
        elsif call_node.name == :expect_response
          expect_response_arguments_supported?(args)
        else
          minitest_expected_arguments_supported?(call_node.name, args)
        end
        supported = true if call_node.name == :expect_response && expected_arguments_supported
        supported &&= expected_arguments_supported
        supported &&= call_node.block && args.length.between?(1, 2) if call_node.name == :assert_throws
        supported = false if call_node.name == :assert_raises && !(call_node.block && minitest_assert_raises_expectation(args))
        supported &&= call_node.block && args.empty? && !pattern_expectation.nil? if %i[assert_pattern refute_pattern].include?(call_node.name)
        if predicate
          literal_subject = RSpecExpectationExtractor.extract_literal(args[0]).first
          subject_operation = RSpecExpectationExtractor.extract_operation(args[0])
          supported &&= literal_subject || subject_operation&.fetch("all_args_literal", false)
        end
        actual = case call_node.name
                 when :assert_equal, :refute_equal, :assert_eq, :assert_match, :refute_match,
                      :assert_in_delta, :refute_in_delta, :assert_in_epsilon, :refute_in_epsilon,
                      :assert_same, :refute_same then args[1]
                 when :assert_includes, :refute_includes, :assert_empty, :refute_empty, :assert_respond_to, :refute_respond_to,
                      :assert_path_exists, :refute_path_exists then args[0]
                 when :assert_throws then call_node.block
                 when :assert_pattern, :refute_pattern then call_node.block
                 when :assert_kind_of, :refute_kind_of, :assert_instance_of, :refute_instance_of then args[1]
                 when :flunk then call_node
                 when :assert, :refute, :assert_nil, :refute_nil, :assert_operator, :refute_operator, :assert_true, :assert_predicate, :refute_predicate then args[0]
                 when :assert_raises then call_node.block
          when :assert_output, :assert_silent then call_node.block
                 when :expect_response then args[4]
                 end
        expected_val =
          case call_node.name
          when :assert, :refute, :assert_true, :flunk, :assert_empty, :refute_empty, :assert_predicate, :refute_predicate,
               :assert_path_exists, :refute_path_exists
            true
          when :assert_pattern, :refute_pattern
            pattern_expectation
          when :assert_operator, :refute_operator
            RSpecExpectationExtractor.extract_literal(args[2]).last
          when :assert_equal, :refute_equal, :assert_eq
            RSpecExpectationExtractor.extract_literal(args[0]).last
          when :assert_includes, :refute_includes
            RSpecExpectationExtractor.extract_include_literal(args[1]).last
          when :assert_respond_to, :refute_respond_to
            RSpecExpectationExtractor.extract_literal(args[1]).last
          when :assert_throws
            RSpecExpectationExtractor.extract_literal(args[0]).last
          when :assert_in_delta, :refute_in_delta, :assert_in_epsilon, :refute_in_epsilon
            minitest_numeric_expectation(call_node.name, args).last
          when :assert_match, :refute_match
            RSpecExpectationExtractor.extract_regexp(args[0]).last
          when :assert_kind_of, :refute_kind_of, :assert_instance_of, :refute_instance_of
            static_minitest_class_name(args[0]).last
          when :assert_nil, :refute_nil
            nil
          when :assert_raises
            expected_exception_names(args)
          when :assert_output
            { "stdout" => args[0] && args[0].is_a?(Prism::RegularExpressionNode) ? RSpecExpectationExtractor.extract_regexp(args[0]).last : RSpecExpectationExtractor.extract_literal(args[0]).last,
              "stderr" => args[1] && args[1].is_a?(Prism::RegularExpressionNode) ? RSpecExpectationExtractor.extract_regexp(args[1]).last : RSpecExpectationExtractor.extract_literal(args[1]).last }
          when :assert_silent
            { "stdout" => "", "stderr" => "" }
          when :expect_response
            RSpecExpectationExtractor.extract_literal(args[4]).last
          end
          ex_id = "#{RSpecExpectationExtractor.source_identity(@test_path)}:script"
        expectation = {
          "example_id" => ex_id,
          "example_description" => "script",
          "expectation_id" => "#{ex_id}:exp#{@script_seq}",
          "sequence_index_in_example" => @script_seq,
          "revision" => @revision,
          "source_location" => { "file" => RSpecExpectationExtractor.source_reference(@test_path), "line" => call_node.location.start_line },
          "source_digest" => @source_digest,
          "setup" => [],
          "scenario_prefix" => RSpecExpectationExtractor.scenario_prefix_entries(@program, call_node.location.start_line),
          "input_types_and_units" => @input_types_and_units,
          "operation" => if output_check && call_node.block
            { "kind" => "block", "source" => call_node.block.location.slice }
          elsif %i[assert_pattern refute_pattern].include?(call_node.name)
            { "kind" => "block", "source" => call_node.block&.location&.slice }
          elsif %i[assert_path_exists refute_path_exists].include?(call_node.name)
            minitest_path_operation(args[0])
          elsif %i[assert_same refute_same].include?(call_node.name)
            { "kind" => "identity_comparison", "expected_expression" => args[0].location.slice,
              "actual_expression" => args[1].location.slice }
          else
            RSpecExpectationExtractor.extract_operation(actual)
          end,
          "block_target" => output_check ? simple_block_target(call_node.block) : nil,
          "sample_eligible" => output_check || (!%i[assert_path_exists refute_path_exists assert_pattern refute_pattern].include?(call_node.name) && RSpecExpectationExtractor.sample_eligible?(actual, comparison ? args[2] : args[0], truthiness: %i[assert refute assert_true].include?(call_node.name))),
          "matcher" => { "polarity" => (call_node.name.to_s.start_with?("refute") ? "not_to" : "to"), "name" => call_node.name.to_s, "supported" => supported }.merge((comparison || predicate) ? { "operator" => operator } : {}),
          "expected_value" => expected_val,
          "expected_exception_message_pattern" => minitest_assert_raises_message_pattern(args),
          "expected_members" => (%i[assert_includes refute_includes].include?(call_node.name) ? [expected_val] : nil),
          "state_and_side_effects" => { "stateful_block" => !call_node.block.nil?, "preserves_sequential_state" => true },
          "preconditions" => [],
          "stubs_and_mocks" => [],
          "extraction_status" => if supported
                                    "extracted"
                                  elsif !expected_arguments_supported
                                    "unsupported_expected_expression"
                                  else
                                    "unsupported_matcher"
                                  end,
          "unsupported_reason" => if supported
                                    nil
                                  elsif !expected_arguments_supported
                                    "expected expression is not a supported literal"
                                  elsif MINITEST_ASSERTION_NAMES.include?(call_node.name) || call_node.name == :expect_response
                                    "expected a literal operator and supported argument shape"
                                  else
                                    "unsupported Minitest assertion #{call_node.name}"
                                  end
        }
        @expectations << expectation
        @expectation_classes[expectation["expectation_id"]] = nil
      end

      def expect_response_arguments_supported?(args)
        return false unless args.length.between?(5, 6)

        status_ok, status = RSpecExpectationExtractor.extract_literal(args[4])
        status_ok && status.is_a?(Integer)
      end

      def minitest_expected_arguments_supported?(name, args)
        case name
        when :assert_equal, :refute_equal, :assert_eq
          args.length.between?(2, 3) && RSpecExpectationExtractor.extract_literal(args[0]).first
        when :assert_includes, :refute_includes
          args.length.between?(2, 3) && RSpecExpectationExtractor.extract_include_literal(args[1]).first
        when :assert_respond_to, :refute_respond_to
          args.length.between?(2, 3) && RSpecExpectationExtractor.extract_literal(args[1]).then { |ok, value| ok && value.is_a?(Hash) && value["type"] == "symbol" }
        when :assert_throws
          args.length.between?(1, 2) && RSpecExpectationExtractor.extract_literal(args[0]).first
        when :assert_same, :refute_same
          args.length.between?(2, 3) && args.first(2).all? { |argument| !argument.location.slice.to_s.empty? }
        when :assert_in_delta, :refute_in_delta, :assert_in_epsilon, :refute_in_epsilon
          minitest_numeric_expectation(name, args).first
        when :assert_operator, :refute_operator
          args.length.between?(3, 4) && RSpecExpectationExtractor.extract_literal(args[2]).first
        when :assert_raises
          !minitest_assert_raises_expectation(args).nil?
        when :assert_output
          args.length <= 2 && args.all? do |arg|
            arg.is_a?(Prism::NilNode) || arg.is_a?(Prism::StringNode) ||
              (arg.is_a?(Prism::RegularExpressionNode) && RSpecExpectationExtractor.extract_regexp(arg).first)
          end
        when :assert_path_exists, :refute_path_exists
          args.length.between?(1, 2) && minitest_path_argument_supported?(args[0])
        else
          true
        end
      end

      def minitest_path_argument_supported?(argument)
        literal, value = RSpecExpectationExtractor.extract_literal(argument)
        (literal && value.is_a?(String)) || argument.is_a?(Prism::LocalVariableReadNode) || argument.is_a?(Prism::InstanceVariableReadNode)
      end

      def minitest_path_operation(argument)
        literal, value = RSpecExpectationExtractor.extract_literal(argument)
        if literal && value.is_a?(String)
          { "kind" => "filesystem_path", "path" => value }
        else
          { "kind" => "filesystem_path", "path_expression" => argument.location.slice }
        end
      end

      def minitest_assert_raises_expectation(args)
        custom_message_shape = args.length == 3 && RSpecExpectationExtractor.extract_regexp(args[1]).first
        exception_nodes = custom_message_shape ? args.first(1) : args
        return nil if exception_nodes.empty?
        return nil unless exception_nodes.all? { |argument| static_minitest_class_name(argument).first }

        exception_nodes
      end

      def expected_exception_names(args)
        exception_nodes = minitest_assert_raises_expectation(args)
        return unless exception_nodes

        names = exception_nodes.map { |argument| static_minitest_class_name(argument).last }
        names.length == 1 ? names.first : names
      end

      def minitest_assert_raises_message_pattern(args)
        return unless minitest_assert_raises_expectation(args) && args.length == 3

        RSpecExpectationExtractor.extract_regexp(args[1]).last
      end

      def minitest_numeric_expectation(name, args)
        return [false, nil] unless args.length.between?(2, 4)

        value_ok, value = RSpecExpectationExtractor.extract_literal(args[0])
        tolerance_ok, tolerance = if args.length >= 3
          RSpecExpectationExtractor.extract_literal(args[2])
        else
          [true, 0.001]
        end
        return [false, nil] unless value_ok && value.is_a?(Numeric) && tolerance_ok && tolerance.is_a?(Numeric) && tolerance >= 0

        comparison = name.to_s.include?("epsilon") ? "relative_delta" : "absolute_delta"
        [true, { "comparison" => comparison, "value" => value, "tolerance" => tolerance }]
      end

      def simple_block_target(block)
        return unless block.is_a?(Prism::BlockNode) && block.body.is_a?(Prism::StatementsNode)
        return unless block.body.body.one?

        call = block.body.body.first
        return unless call.is_a?(Prism::CallNode) && call.receiver
        operation = RSpecExpectationExtractor.extract_operation(call)
        operation if operation && operation["receiver"].is_a?(String)
      end

      def visit_class_node(node)
        prev = @current_class
        @current_class = node.constant_path&.location&.slice&.sub(/\A::/, "")
        super
      ensure
        @current_class = prev
      end

      def visit_def_node(node)
        @method_depth += 1
        name = node.name.to_s
        if name == "setup"
          @setup_methods << { "name" => name, "line" => node.location.start_line, "class" => @current_class }.compact
        elsif name.start_with?("test_")
          @inside_test = true
          ex_id = "#{RSpecExpectationExtractor.source_identity(@test_path)}:L#{node.location.start_line}:#{name}"
          seq = 0
          mocks = []
          preconditions = []
          local_setup = RSpecExpectationExtractor.local_setup_entries(node)
          mock_variable_assignments = Hash.new { |assignments, variable| assignments[variable] = [] }
          mock_variable_finder = Class.new(Prism::Visitor) do
            define_method(:initialize) { |assignments| super(); @assignments = assignments }
            define_method(:visit_local_variable_write_node) do |write|
              value = write.value
              is_mock = value.is_a?(Prism::CallNode) && value.name == :new && value.receiver&.location&.slice == "Minitest::Mock"
              @assignments[write.name] << is_mock
              super(write)
            end
          end.new(mock_variable_assignments)
          node.body&.accept(mock_variable_finder)
          mock_variables = mock_variable_assignments.filter_map do |variable, assignments|
            variable if assignments.one? && assignments.first
          end
          finder = Class.new(Prism::Visitor) do
            define_method(:initialize) { |cb, mock_variables| super(); @cb = cb; @mock_variables = mock_variables }
            define_method(:visit_call_node) do |n|
              mock_kind = nil
              if MINITEST_MOCK_CALL_NAMES.include?(n.name)
                mock_kind = n.name.to_s
              elsif n.name == :new && n.receiver && n.receiver.location.slice == "Minitest::Mock"
                mock_kind = "Minitest::Mock.new"
              elsif %i[expect verify].include?(n.name) && n.receiver.is_a?(Prism::LocalVariableReadNode) && @mock_variables.include?(n.receiver.name)
                mock_kind = n.name.to_s
              end
              if mock_kind
                mocks << RSpecExpectationExtractor.mock_call_record(n, mock_kind)
                preconditions << RSpecExpectationExtractor.mock_dependency_precondition(mock_kind, n.location.start_line)
              end
              @cb.call(n) if RSpecExpectationExtractor.minitest_assertion_name?(n.name) && n.receiver.nil?
              super(n)
            end
          end.new(lambda { |call_node|
            seq += 1
            args = call_node.arguments ? call_node.arguments.arguments : []
            comparison = %i[assert_operator refute_operator].include?(call_node.name)
            predicate = %i[assert_predicate refute_predicate].include?(call_node.name)
            operator = args[1].unescaped if comparison && args[1].is_a?(Prism::SymbolNode)
            operator = args[1].unescaped if predicate && args[1].is_a?(Prism::SymbolNode)
            class_check = %i[assert_kind_of refute_kind_of assert_instance_of refute_instance_of].include?(call_node.name)
            match_check = %i[assert_match refute_match].include?(call_node.name)
            output_check = %i[assert_output assert_silent].include?(call_node.name)
            output_args_ok = if call_node.name == :assert_silent
                              args.empty? && call_node.block
                            elsif call_node.name == :assert_output
                              call_node.block && args.length <= 2 && args.all? do |arg|
                                arg.is_a?(Prism::NilNode) || arg.is_a?(Prism::StringNode) ||
                                  (arg.is_a?(Prism::RegularExpressionNode) && RSpecExpectationExtractor.extract_regexp(arg).first)
                              end
                            else
                              false
                            end
            supported = MINITEST_ASSERTION_NAMES.include?(call_node.name) &&
                        (!comparison || (MINITEST_COMPARISONS.include?(operator) && args.length.between?(3, 4))) &&
                        (!predicate || (MINITEST_PREDICATE_OPERATORS.include?(operator) && args.length.between?(2, 3))) &&
                        (!output_check || !!output_args_ok)
            pattern_expectation = %i[assert_pattern refute_pattern].include?(call_node.name) ? extract_minitest_pattern_expectation(call_node.block) : nil
            expected_arguments_supported = if %i[assert_pattern refute_pattern].include?(call_node.name)
              args.empty? && !pattern_expectation.nil?
            elsif call_node.name == :expect_response
              expect_response_arguments_supported?(args)
            else
              minitest_expected_arguments_supported?(call_node.name, args)
            end
            supported = true if call_node.name == :expect_response && expected_arguments_supported
            supported &&= expected_arguments_supported
            supported &&= call_node.block && args.length.between?(1, 2) if call_node.name == :assert_throws
            supported = false if call_node.name == :assert_raises && !(call_node.block && minitest_assert_raises_expectation(args))
            supported &&= call_node.block && args.empty? && !pattern_expectation.nil? if %i[assert_pattern refute_pattern].include?(call_node.name)
            if predicate
              literal_subject = RSpecExpectationExtractor.extract_literal(args[0]).first
              subject_operation = RSpecExpectationExtractor.extract_operation(args[0])
              supported &&= literal_subject || subject_operation&.fetch("all_args_literal", false)
            end
            supported &&= static_minitest_class_name(args[0]).first if class_check
            supported &&= RSpecExpectationExtractor.extract_regexp(args[0]).first if match_check
            actual = case call_node.name
                     when :assert_equal, :refute_equal, :assert_eq, :assert_match, :refute_match,
                          :assert_in_delta, :refute_in_delta, :assert_in_epsilon, :refute_in_epsilon,
                          :assert_same, :refute_same then args[1]
                     when :assert_includes, :refute_includes, :assert_empty, :refute_empty, :assert_respond_to, :refute_respond_to,
                          :assert_path_exists, :refute_path_exists then args[0]
                     when :assert_throws, :assert_pattern, :refute_pattern then call_node.block
                     when :assert_kind_of, :refute_kind_of, :assert_instance_of, :refute_instance_of then args[1]
                     when :flunk then call_node
                     when :assert, :refute, :assert_nil, :refute_nil, :assert_operator, :refute_operator, :assert_true, :assert_predicate, :refute_predicate then args[0]
                     when :assert_raises, :assert_output, :assert_silent then call_node.block
                     when :expect_response then args[4]
                     end
            expected_val =
              case call_node.name
              when :assert, :refute, :assert_true, :flunk, :assert_empty, :refute_empty, :assert_predicate, :refute_predicate,
                   :assert_path_exists, :refute_path_exists
                true
              when :assert_pattern, :refute_pattern
                pattern_expectation
              when :assert_operator, :refute_operator
                RSpecExpectationExtractor.extract_literal(args[2]).last
              when :assert_equal, :refute_equal, :assert_eq
                RSpecExpectationExtractor.extract_literal(args[0]).last
              when :assert_includes, :refute_includes
                RSpecExpectationExtractor.extract_include_literal(args[1]).last
              when :assert_respond_to, :refute_respond_to
                RSpecExpectationExtractor.extract_literal(args[1]).last
              when :assert_throws
                RSpecExpectationExtractor.extract_literal(args[0]).last
              when :assert_same, :refute_same
                { "comparison" => "identity", "expected_expression" => args[0].location.slice }
              when :assert_in_delta, :refute_in_delta, :assert_in_epsilon, :refute_in_epsilon
                minitest_numeric_expectation(call_node.name, args).last
              when :assert_match, :refute_match
                RSpecExpectationExtractor.extract_regexp(args[0]).last
              when :assert_kind_of, :refute_kind_of, :assert_instance_of, :refute_instance_of
                static_minitest_class_name(args[0]).last
              when :assert_nil, :refute_nil
                nil
              when :assert_raises
                expected_exception_names(args)
              when :assert_output
                { "stdout" => args[0] && args[0].is_a?(Prism::RegularExpressionNode) ? RSpecExpectationExtractor.extract_regexp(args[0]).last : RSpecExpectationExtractor.extract_literal(args[0]).last,
                  "stderr" => args[1] && args[1].is_a?(Prism::RegularExpressionNode) ? RSpecExpectationExtractor.extract_regexp(args[1]).last : RSpecExpectationExtractor.extract_literal(args[1]).last }
              when :assert_silent
                { "stdout" => "", "stderr" => "" }
              when :expect_response
                RSpecExpectationExtractor.extract_literal(args[4]).last
              end
            expectation = {
              "example_id" => ex_id,
              "example_description" => name,
              "expectation_id" => "#{ex_id}:exp#{seq}",
              "sequence_index_in_example" => seq,
              "revision" => @revision,
              "source_location" => { "file" => RSpecExpectationExtractor.source_reference(@test_path), "line" => call_node.location.start_line },
              "source_digest" => @source_digest,
              "setup" => local_setup.map(&:dup),
              "scenario_prefix" => RSpecExpectationExtractor.scenario_prefix_entries(node, call_node.location.start_line),
              "input_types_and_units" => @input_types_and_units,
              "operation" => if (output_check || %i[assert_pattern refute_pattern].include?(call_node.name)) && call_node.block
                { "kind" => "block", "source" => call_node.block.location.slice }
              elsif %i[assert_path_exists refute_path_exists].include?(call_node.name)
                minitest_path_operation(args[0])
              elsif %i[assert_same refute_same].include?(call_node.name)
                { "kind" => "identity_comparison", "expected_expression" => args[0].location.slice,
                  "actual_expression" => args[1].location.slice }
              else
                RSpecExpectationExtractor.extract_operation(actual)
              end,
              "block_target" => output_check ? simple_block_target(call_node.block) : nil,
              "sample_eligible" => output_check || (!%i[assert_path_exists refute_path_exists assert_pattern refute_pattern].include?(call_node.name) && RSpecExpectationExtractor.sample_eligible?(actual, comparison ? args[2] : args[0], truthiness: %i[assert refute assert_true].include?(call_node.name))),
              "matcher" => { "polarity" => (call_node.name.to_s.start_with?("refute") ? "not_to" : "to"), "name" => call_node.name.to_s, "supported" => supported }.merge((comparison || predicate) ? { "operator" => operator } : {}),
              "expected_value" => expected_val,
              "expected_exception_message_pattern" => minitest_assert_raises_message_pattern(args),
              "expected_members" => (%i[assert_includes refute_includes].include?(call_node.name) ? [expected_val] : nil),
              "state_and_side_effects" => { "stateful_block" => !call_node.block.nil?, "preserves_sequential_state" => true },
              "preconditions" => preconditions.dup,
              "stubs_and_mocks" => mocks.map(&:dup),
              "extraction_status" => if supported
                                        "extracted"
                                      elsif !expected_arguments_supported
                                        "unsupported_expected_expression"
                                      else
                                        "unsupported_matcher"
                                      end,
              "unsupported_reason" => if supported
                                        nil
                                      elsif !expected_arguments_supported
                                        "expected expression is not a supported literal"
                                      elsif MINITEST_ASSERTION_NAMES.include?(call_node.name) || call_node.name == :expect_response
                                        "expected a literal operator and supported argument shape"
                                      else
                                        "unsupported Minitest assertion #{call_node.name}"
                                      end
            }
            @expectations << expectation
            @expectation_classes[expectation["expectation_id"]] = @current_class
          }, mock_variables)
          before_count = @expectations.length
          node.body&.accept(finder)
          @expectations[before_count..].each do |exp|
            exp["stubs_and_mocks"] = mocks.map(&:dup)
            exp["preconditions"] = preconditions.dup
          end
        end
        super
      ensure
        @inside_test = false if name.start_with?("test_")
        @method_depth -= 1
      end
    end
  end
end
