# frozen_string_literal: true

require "fileutils"
require "digest"
require "json"
require "prism"
require "rbconfig"
require "rspec/core"
require "rspec/expectations"
if ENV["GEN_RUNTIME_EXTENDED"] == "1"
  require_relative "gen_matcher_adapter"
  require_relative "gen_extended"
  require_relative "gen_bytecode" if ENV["GEN_SEMANTICS"] == "1"
  require_relative "gen_logical_runtime"
end

module RailsFormal
  # GEN-01.W1 (#290): in-process RSpec runtime observation hook.
  #
  # The hook is loaded with `rspec --require`.  It records every executed
  # example through RSpec notifications and observes `expect(...).to/not_to`
  # through the expectation target.  Simple `expect(Class.method(args)).to
  # eq(expected)` sites are parsed with Prism and the evaluated arguments are
  # captured once with TracePoint (never by re-evaluating the target call).
  # The matcher's expected value is the only oracle; observed results are
  # recorded separately as `actual`.  Anything outside the typed Int/Bool
  # subset or ambiguous is reported in `issues` without inventing an
  # assertion.
  module GenRuntimeHook
    HOOK_PATH = File.expand_path(__FILE__).tr("\\", "/")
    HOOK_PATH_NORMALIZED = Gem.win_platform? ? HOOK_PATH.downcase : HOOK_PATH

    class SiteVisitor < Prism::Visitor
      attr_reader :sites

      def initialize(path)
        super()
        @path = path
        @sites = []
        @messages = {}
      end

      def visit_call_node(node)
        if defined?(GenExtended) && %i[it specify example].include?(node.name) && !node.receiver &&
           Prism::BlockNode === node.block && Prism::StatementsNode === node.block.body
          statements = node.block.body.body
          if (message = GenMessage.decode(statements))
            action = statements[1]
            assertion = statements.length == 2 ? statements.first : statements.last
            @messages[assertion] = [message, action]
          elsif (ordered = GenOrdered.group(statements))
            ordered.each_with_index { |row, i| @messages[statements[i]] = [row, statements.last] }
          end
        end
        if expectation_verb_call?(node)
          @sites << build_site(node)
        end
        super
      end

      private

      def expectation_verb_call?(node)
        %i[to not_to to_not].include?(node.name) &&
          node.receiver.is_a?(Prism::CallNode) &&
          node.receiver.name == :expect &&
          node.receiver.receiver.nil?
      end

      def build_site(node)
        verb = node.name == :to ? :to : :not_to
        to_line = node.message_loc ? node.message_loc.start_line : node.location.start_line
        expect_node = node.receiver
        reasons = []
        if (entry = @messages[node])
          message, action = entry
          return {path: @path, verb: verb, to_line: to_line, start_line: node.location.start_line,
                  end_line: node.location.end_line, target_start: action.location.start_line,
                  target_end: action.location.end_line, target_method: action.name, message: message,
                  supported: true}
        end
        effect = nil
        predicate = nil
        if defined?(GenExtended) && expect_node.block
          target = GenExtended.block_action(expect_node)
          matcher_node = node.arguments&.arguments&.first
          effect = GenExtended.block_effects(expect_node, matcher_node, verb == :to) if Prism::CallNode === matcher_node
          reasons << "unsupported block matcher" unless effect
        else
          expect_args = expect_node.arguments&.arguments || []
          reasons << "expect must receive exactly one value argument" unless expect_args.length == 1 && !expect_node.block
          target = expect_args.first
        end
        reasons << "block on expectation verb is unsupported" if node.block
        target_info = analyze_target(target)
        reasons.concat(target_info[:reasons])

        matcher_args = node.arguments&.arguments || []
        matcher = matcher_args.first
        if defined?(GenMatcherAdapter)
          predicate = GenSatisfy.decode(matcher) if Prism::CallNode === matcher && matcher.name == :satisfy
          reasons << "unsupported matcher expression" unless matcher_args.length == 1 && matcher.is_a?(Prism::CallNode)
        elsif !(matcher_args.length == 1 &&
               matcher.is_a?(Prism::CallNode) &&
               matcher.name == :eq &&
               matcher.receiver.nil? &&
               matcher.block.nil? &&
               (matcher.arguments&.arguments || []).length == 1)
          reasons << "only eq(expected) matcher syntax is supported"
        end

        {
          path: @path,
          verb: verb,
          to_line: to_line,
          start_line: node.location.start_line,
          end_line: node.location.end_line,
          target_start: target_info[:start_line],
          target_end: target_info[:end_line],
          effect: effect, predicate: predicate,
          target_name: target_info[:target_name],
          target_method: target_info[:target_method],
          supported: reasons.empty?,
          reason: reasons.join("; ")
        }
      end

      def analyze_target(node)
        unless node.is_a?(Prism::CallNode)
          return {reasons: ["target is not a simple Class.method(args) call"]}
        end

        reasons = []
        reasons << "target call has a block" if node.block
        reasons << "safe navigation target is unsupported" if node.safe_navigation?

        receiver = node.receiver
        dynamic_class = receiver.is_a?(Prism::CallNode) &&
                        receiver.name == :described_class &&
                        receiver.receiver.nil? &&
                        receiver.block.nil? &&
                        (receiver.arguments&.arguments || []).empty?
        const_name = if receiver.is_a?(Prism::ConstantReadNode) || receiver.is_a?(Prism::ConstantPathNode)
                       receiver.full_name.to_s.sub(/\A::/, "")
                     elsif dynamic_class
                       nil
                     end
        unless const_name && !const_name.empty? || dynamic_class || (defined?(GenMatcherAdapter) && receiver)
          reasons << "target receiver is not a constant class or module"
        end

        args = node.arguments&.arguments || []
        if args.any? do |arg|
             arg.is_a?(Prism::SplatNode) ||
               (arg.is_a?(Prism::KeywordHashNode) && !defined?(GenMatcherAdapter)) ||
               arg.is_a?(Prism::BlockArgumentNode) ||
               arg.is_a?(Prism::ForwardingArgumentsNode)
           end
          reasons << "splat, keyword, block and forwarding arguments are unsupported"
        end

        method_name = node.name
        if defined?(GenBytecode) && method_name == :public_send && Prism::SymbolNode === args.first
          method_name = args.first.unescaped.to_sym
        end
        {
          reasons: reasons,
          target_name: const_name ? "#{const_name}.#{method_name}" : nil,
          target_method: method_name,
          start_line: node.location.start_line,
          end_line: node.location.end_line
        }
      end
    end

    class Listener
      def example_started(notification)
        GenRuntimeHook.example_started(notification)
      end

      def example_passed(notification)
        GenRuntimeHook.example_finished(notification, "passed")
      end

      def example_failed(notification)
        GenRuntimeHook.example_finished(notification, "failed")
      end

      def example_pending(notification)
        GenRuntimeHook.example_finished(notification, "pending")
      end

      def close(_notification)
        GenRuntimeHook.finish!
      end
    end

    module ExpectationProbe
      def to(matcher = nil, message = nil, &block)
        RailsFormal::GenRuntimeHook.observe_expectation(:to, self, matcher, caller_locations(1, 80)) { super }
      end

      def not_to(matcher = nil, message = nil, &block)
        RailsFormal::GenRuntimeHook.observe_expectation(:not_to, self, matcher, caller_locations(1, 80)) { super }
      end

      def to_not(matcher = nil, message = nil, &block)
        RailsFormal::GenRuntimeHook.observe_expectation(:not_to, self, matcher, caller_locations(1, 80)) { super }
      end
    end

    @records = []
    @sites_by_path = {}
    @source_bindings = {}
    @parsed_files = {}
    @parse_errors = {}
    @target_method_names = {}
    @tracepoint = nil
    @finished = false
    @gem_roots = nil
    @mutex = Mutex.new
    @site_mutex = Mutex.new

    module_function

    def normalize_path(path)
      return nil if path.nil?

      text = path.to_s
      return nil if text.empty?

      expanded = File.exist?(text) ? File.realpath(text) : File.expand_path(text)
      normalized = expanded.tr("\\", "/")
      Gem.win_platform? ? normalized.downcase : normalized
    rescue SystemCallError, ArgumentError
      nil
    end

    def int_bool?(value)
      value.is_a?(Integer) || value == true || value == false
    end

    def value_type(value)
      klass = value.class.name
      klass.is_a?(String) && !klass.empty? ? klass : "unknown"
    end

    def gem_roots
      @gem_roots ||= (Gem.path + [RbConfig::CONFIG["rubylibdir"], RbConfig::CONFIG["rubyarchdir"]])
                     .compact
                     .map { |path| normalize_path(path) }
                     .compact
                     .uniq
    end

    def excluded_path?(normalized)
      return true if normalized.nil?
      return true if normalized == HOOK_PATH_NORMALIZED

      gem_roots.any? { |root| normalized == root || normalized.start_with?("#{root}/") }
    end

    def parse_file(path)
      normalized = normalize_path(path)
      return [] if normalized.nil?

      @site_mutex.synchronize do
        return @sites_by_path[normalized] if @parsed_files[normalized]

        @parsed_files[normalized] = true
        begin
          source = File.binread(path)
          @source_bindings[normalized] = [File.realpath(path), Digest::SHA256.hexdigest(source)]
          parsed = Prism.parse(source, filepath: path.to_s)
          if parsed.errors.empty?
            visitor = SiteVisitor.new(normalized)
            parsed.value.accept(visitor)
            @sites_by_path[normalized] = visitor.sites
          else
            @parse_errors[normalized] = parsed.errors.map(&:message).join("; ")
            @sites_by_path[normalized] = []
          end
        rescue SystemCallError, EncodingError => error
          @parse_errors[normalized] = error.class.name
          @sites_by_path[normalized] = []
        end
        @sites_by_path[normalized]
      end
    end

    def collect_candidate_files
      files = {}
      begin
        RSpec.world.all_examples.each do |example|
          metadata = example.metadata
          [metadata[:absolute_file_path], metadata[:file_path]].each do |path|
            next if path.nil? || path.to_s.empty?

            absolute = File.absolute_path?(path.to_s) ? path.to_s : File.expand_path(path.to_s)
            normalized = normalize_path(absolute)
            files[normalized] = absolute if normalized && File.file?(absolute)
          end
        end
      rescue StandardError
        nil
      end

      Array($LOADED_FEATURES).each do |feature|
        next unless feature.to_s.end_with?(".rb")

        normalized = normalize_path(feature)
        next if excluded_path?(normalized)
        next unless File.file?(feature.to_s)
        next unless normalized.end_with?("_spec.rb") ||
                    normalized.include?("/spec/") ||
                    normalized.include?("/specs/") ||
                    normalized.include?("/support/")

        files[normalized] = feature.to_s
      end
      files
    end

    def prepare!
      files = collect_candidate_files
      files.each_value { |path| parse_file(path) }
      @site_mutex.synchronize do
        @target_method_names = {}
        @sites_by_path.each_value do |sites|
          sites.each do |site|
            @target_method_names[site[:target_method]] = true if site[:target_method]
          end
        end
      end
      enable_tracepoint!
    end

    def enable_tracepoint!
      return if @tracepoint

      @tracepoint = TracePoint.new(:call) { |tp| handle_call(tp) }
      @tracepoint.enable
    end

    def handle_call(tp)
      state = Thread.current[:gen_runtime_hook_state]
      return unless state && state[:active]
      return unless @target_method_names[tp.method_id]
      projection = GenMatcherAdapter.input_projection(tp.self, tp.method_id) if defined?(GenMatcherAdapter)
      if projection
        target = projection.first
      elsif Module === tp.self && tp.self.name && !tp.self.name.empty?
        target = "#{tp.self.name}.#{tp.method_id}"
      else
        return
      end

      matched_path = nil
      matched_line = nil
      caller_locations(1, 30).each do |location|
        raw = location.absolute_path || location.path
        next if raw.nil? || raw.to_s.empty?

        path = normalize_path(raw)
        next if path.nil?

        sites = @sites_by_path[path]
        next unless sites

        line = location.lineno
        found = sites.any? do |site|
          site[:target_method] == tp.method_id &&
            line >= site[:target_start] &&
            line <= site[:target_end]
        end
        next unless found

        matched_path = path
        matched_line = line
        break
      end
      return if matched_path.nil?

      snapshot = if projection
                   params = tp.parameters.to_h { |_, name| [name, tp.binding.local_variable_get(name)] }
                   values = projection.last.call(tp.self, params.freeze)
                   ok = Array === values && !values.empty? && values.all? { |v| int_bool?(v) }
                   {ok: ok, args: ok ? values.dup : nil, reason: "invalid input projection"}
                 else
                   snapshot_arguments(tp)
                 end
      state[:calls] << {
        path: matched_path,
        line: matched_line,
        method_id: tp.method_id,
        target: target,
        implementation: (GenBytecode.capture(tp) if defined?(GenBytecode) && !projection),
        projected: !projection.nil?,
        args_ok: snapshot[:ok],
        args: snapshot[:args],
        reason: snapshot[:reason]
      }
    rescue StandardError
      nil
    end

    def snapshot_arguments(tp)
      parameters = tp.parameters
      if parameters.any? { |kind, _name| %i[key keyreq keyrest].include?(kind) }
        return {ok: false, args: nil, reason: "keyword arguments are not supported"}
      end

      unless parameters.all? { |kind, _name| %i[req opt rest block].include?(kind) }
        return {ok: false, args: nil, reason: "unsupported parameter shape"}
      end

      binding = tp.binding
      args = []
      parameters.each do |kind, name|
        next if kind == :block
        return {ok: false, args: nil, reason: "anonymous parameter is unsupported"} if name.nil?

        value = binding.local_variable_get(name)
        if kind == :rest
          return {ok: false, args: nil, reason: "rest parameter is not an Array"} unless value.is_a?(Array)

          args.concat(value)
        else
          args << value
        end
      end

      invalid_index = args.index { |value| !int_bool?(value) }
      if invalid_index
        invalid = args.fetch(invalid_index)
        return {
          ok: false,
          args: nil,
          reason: "argument value is not Int or Bool (got #{value_type(invalid)})"
        }
      end

      {ok: true, args: args, reason: nil}
    rescue NameError, ArgumentError
      {ok: false, args: nil, reason: "runtime argument capture failed"}
    end

    def example_started(notification)
      example = notification.example
      metadata = example.metadata
      path = metadata[:file_path] || metadata[:absolute_file_path] || example.location.to_s.sub(/:\d+\z/, "")
      line = metadata[:line_number] || example.location.to_s[/:(\d+)\z/, 1].to_i
      record = {
        "id" => example.id.to_s,
        "spec_path" => metadata[:rerun_file_path] || path,
        "path" => path.to_s,
        "line" => line.to_i,
        "status" => nil,
        "assertions" => [],
        "issues" => []
      }
      @mutex.synchronize { @records << record }
      Thread.current[:gen_runtime_hook_state] = {
        active: true,
        calls: [],
        call_cursor: 0,
        example: record
      }
    end

    def example_finished(notification, status)
      example = notification.example
      state = Thread.current[:gen_runtime_hook_state]
      record = if state && state[:example] && state[:example]["id"] == example.id.to_s
                 state[:example]
               else
                 @records.reverse.find { |row| row["id"] == example.id.to_s }
               end
      state[:active] = false if state
      return unless record

      record["status"] = status
      case status
      when "pending"
        record["issues"] << "example is pending"
      when "failed"
        if record["assertions"].empty? && record["issues"].empty?
          record["issues"] << "example failed without captured assertions"
        end
      when "passed"
        if state && state[:example].equal?(record)
          Array(state[:messages]).each { |site| bind_message(record, state[:calls], site) }
        end
        if record["assertions"].empty? && record["issues"].empty?
          record["issues"] << "no supported assertion observed"
        end
      end
      Thread.current[:gen_runtime_hook_state] = nil if state && state[:active] == false
    end

    def bind_message(record, calls, site)
      row = site.fetch(:message)
      hits = calls.select do |c|
        c[:path] == site[:path] && c[:line].between?(site[:target_start], site[:target_end]) &&
          c[:method_id] == site[:target_method] && row["target"].start_with?(c[:target] + "#mock(")
      end
      unless hits.one? && hits.first[:args_ok] && hits.first[:args] == row["input"] &&
             row["target"].start_with?(hits.first[:target] + "#mock(")
        return add_issue(record, "unbound or ambiguous message action")
      end
      record["assertions"] << row.merge("definition"=>@source_bindings.fetch(site[:path]),
        "interpretation"=>"message_constraint", "input_projection"=>"arguments")
    end

    def find_site(locations, verb)
      locations.each do |location|
        raw = location.absolute_path || location.path
        next if raw.nil? || raw.to_s.empty?
        next if raw.to_s.start_with?("<internal:")

        normalized = normalize_path(raw)
        next if excluded_path?(normalized)
        next unless File.file?(raw.to_s)

        sites = parse_file(raw.to_s)
        candidates = sites.select { |site| site[:verb] == verb && site[:to_line] == location.lineno }
        if candidates.empty?
          candidates = sites.select do |site|
            site[:verb] == verb &&
              location.lineno >= site[:start_line] &&
              location.lineno <= site[:end_line]
          end
        end
        return [normalized, location.lineno, candidates] unless candidates.empty?
      end
      nil
    end

    def matcher_name(matcher)
      return "nil" if matcher.nil?

      name = matcher.class.name
      name.is_a?(String) && !name.empty? ? name : "unknown"
    end

    def observe_expectation(verb, expectation_target, matcher, locations)
      state = Thread.current[:gen_runtime_hook_state]
      return yield unless state && state[:active]
      block_target = defined?(GenExtended) && RSpec::Expectations::BlockExpectationTarget === expectation_target
      if block_target
        state[:call_cursor] = state[:calls].length
        result = yield
      end
      if state[:active]
        begin
          record_expectation(verb, expectation_target, matcher, locations, state)
        rescue StandardError => error
          add_issue(state[:example], "internal observation error: #{error.class}")
        end
      end
      block_target ? result : yield
    end

    def add_issue(record, message)
      return unless record

      @mutex.synchronize { record["issues"] << message.to_s } unless record["issues"].include?(message.to_s)
    end

    def effect_matches?(matcher, tree)
      return matcher.class.name == effect_class(tree) if Hash === tree
      klass = tree.first == "or" ? RSpec::Matchers::BuiltIn::Compound::Or : RSpec::Matchers::BuiltIn::Compound::And
      matcher.class == klass && effect_matches?(matcher.matcher_1, tree[1]) && effect_matches?(matcher.matcher_2, tree[2])
    end

    def effect_leaves(matcher)
      if matcher.class == RSpec::Matchers::BuiltIn::Compound::And
        effect_leaves(matcher.matcher_1) + effect_leaves(matcher.matcher_2)
      else
        [matcher.class.name]
      end
    end

    def effect_class(effect)
      suffix = effect.fetch("suffix").delete_prefix("#perform_enqueued_jobs")
      case suffix
      when /\A#have_enqueued_job/ then "RSpec::Rails::Matchers::ActiveJob::HaveEnqueuedJob"
      when /\A#raise_error/ then "RSpec::Matchers::BuiltIn::RaiseError"
      when /\A#change\(/
        return "RSpec::Matchers::BuiltIn::ChangeRelatively" if suffix.end_with?(".by")
        return "RSpec::Matchers::BuiltIn::ChangeFromValue" if suffix.end_with?(".from_to")
        "RSpec::Matchers::BuiltIn::Change"
      end
    end

    def record_expectation(verb, expectation_target, matcher, locations, state)
      record = state[:example]
      calls = state[:calls]
      cursor = state[:call_cursor] || 0
      relevant_calls = calls[cursor..] || []
      state[:call_cursor] = calls.length

      found = find_site(locations, verb)
      unless found
        add_issue(record, "no unique static expectation site found for #{verb}")
        return
      end

      site_path, site_line, candidates = found
      unless candidates.length == 1
        add_issue(record, "ambiguous static expectation sites (#{candidates.length}) at #{site_path}:#{site_line}")
        return
      end

      site = candidates.first
      unless site[:supported]
        add_issue(record, "unsupported expectation: #{site[:reason]}")
        return
      end

      if site[:message]
        if %w[RSpec::Mocks::Matchers::Receive RSpec::Mocks::Matchers::HaveReceived].include?(matcher.class.name)
          (state[:messages] ||= []) << site
        else
          add_issue(record, "unrecognized message matcher")
        end
        return
      end
      actual = expectation_target.target
      decoded = if site[:effect] && RSpec::Expectations::BlockExpectationTarget === expectation_target
                  tree = site[:effect].first["tree"]
                  if tree ? effect_matches?(matcher, tree) : effect_leaves(matcher) == site[:effect].map { |e| effect_class(e) }
                    effects = site[:effect].map { |e| e.merge("interpretation"=>"effect_constraint") }
                    effects.first
                  end
                elsif defined?(GenLogicalRuntime) && GenLogicalRuntime.logical?(matcher)
                  tree = GenLogicalRuntime.decode(matcher,negative:verb != :to)
                  if tree && Integer === actual
                    {"relation"=>"predicate", "predicate"=>tree, "actual"=>actual,
                     "suffix"=>"", "interpretation"=>"output_predicate"}
                  end
                elsif site[:predicate] && matcher.instance_of?(RSpec::Matchers::BuiltIn::Satisfy)
                  {"relation"=>"predicate", "predicate"=>site[:predicate], "actual"=>actual,
                   "suffix"=>"", "interpretation"=>"output_predicate"}
                elsif matcher.instance_of?(RSpec::Matchers::BuiltIn::Eq)
                  if defined?(GenMatcherAdapter) && !int_bool?(matcher.expected)
                    GenMatcherAdapter.literal_equality(matcher.expected, actual)
                  else
                    {"expected"=>matcher.expected, "actual"=>actual, "suffix"=>""}
                  end
                elsif defined?(GenMatcherAdapter)
                  GenMatcherAdapter.decode(matcher, actual)
                end
      unless decoded
        add_issue(record, "unsupported matcher: #{matcher_name(matcher)}")
        return
      end
      expected = decoded["expected"]
      actual = decoded["actual"]
      unless decoded["relation"] == "predicate" || int_bool?(expected)
        add_issue(record, "expected value is not Int or Bool (got #{value_type(expected)})")
        return
      end

      unless site[:effect] || int_bool?(actual)
        add_issue(record, "actual value is not Int or Bool (got #{value_type(actual)})")
        return
      end

      matching_calls = relevant_calls.select do |call|
        call[:path] == site[:path] &&
          call[:method_id] == site[:target_method] &&
          (!site[:target_name] || call[:target] == site[:target_name] ||
            (call[:projected] && call[:target].start_with?(site[:target_name] + "@"))) &&
          call[:line] >= site[:target_start] &&
          call[:line] <= site[:target_end]
      end

      if matching_calls.empty?
        add_issue(
          record,
          "no runtime argument capture for #{site[:target_name]} at line #{site[:start_line]}"
        )
        return
      end
      if matching_calls.length > 1
        add_issue(
          record,
          "ambiguous runtime target calls (#{matching_calls.length}) for #{site[:target_name]} at line #{site[:start_line]}"
        )
        return
      end

      call = matching_calls.first
      unless call[:args_ok]
        add_issue(record, call[:reason] || "unsupported target arguments")
        return
      end

      (effects || [decoded]).each do |observation|
        record["assertions"] << {
          "definition" => @source_bindings.fetch(site_path),
          "input_projection" => call[:projected] ? "declared" : "arguments",
          "target" => call[:target] + observation.fetch("suffix"),
          "input" => call[:args] + (observation.key?("before") ? [observation.fetch("before")] : []),
          "positive" => verb == :to,
          "line" => site[:start_line]
        }.merge(call[:implementation] ? {"implementation"=>call[:implementation]} : {}).merge(observation.slice("expected", "actual", "relation", "upper", "predicate", "interpretation"))
      end
    end

    def finish!
      return if @finished

      @finished = true
      @tracepoint&.disable
      output_path = ENV.fetch("GEN_RUNTIME_OUT")
      payload = { "examples" => @records }
      directory = File.dirname(output_path)
      FileUtils.mkdir_p(directory) unless directory.empty? || File.directory?(directory)
      File.write(output_path, JSON.pretty_generate(payload) + "\n", encoding: "UTF-8")
    end

    def finished?
      @finished
    end
  end
end

RSpec.configure do |config|
  config.before(:suite) { RailsFormal::GenRuntimeHook.prepare! }
end

RSpec::Expectations::ExpectationTarget::InstanceMethods.prepend(
  RailsFormal::GenRuntimeHook::ExpectationProbe
)

RSpec.configuration.reporter.register_listener(
  RailsFormal::GenRuntimeHook::Listener.new,
  :example_started,
  :example_passed,
  :example_failed,
  :example_pending,
  :close
)

at_exit do
  RailsFormal::GenRuntimeHook.finish! unless RailsFormal::GenRuntimeHook.finished? || !ENV.key?("GEN_RUNTIME_OUT")
end
