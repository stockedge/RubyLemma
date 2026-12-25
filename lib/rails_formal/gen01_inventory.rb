# frozen_string_literal: true

require "digest"
require "prism"

module RailsFormal
  # GEN-01.W1 (#290): static, read-only RSpec inventory for an arbitrary Rails
  # application checkout.  The scanner parses *_spec.rb files with Prism and
  # records example definitions, groups, shared groups, include sites, hooks,
  # dynamic generation and unknowns.  It never loads or executes target code,
  # and it makes no completeness or proof claim.  Symlinks are never followed.
  module Gen01Inventory
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gen01_inventory"

    GROUP_CALLS = %w[
      describe context feature example_group
      xdescribe xcontext xfeature xexample_group
      fdescribe fcontext ffeature fexample_group
    ].freeze
    EXAMPLE_CALLS = %w[
      it specify example scenario
      xit xspecify xexample xscenario
      fit fspecify fexample fscenario focus
    ].freeze
    PENDING_EXAMPLE_CALLS = %w[xit xspecify xexample xscenario].freeze
    FOCUSED_EXAMPLE_CALLS = %w[fit fspecify fexample fscenario focus].freeze
    SHARED_GROUP_CALLS = %w[
      shared_examples shared_examples_for shared_context
      xshared_examples xshared_examples_for xshared_context
    ].freeze
    SHARED_INCLUDE_CALLS = %w[
      include_examples include_context it_behaves_like it_should_behave_like
    ].freeze
    HOOK_CALLS = %w[
      before after around
      prepend_before append_after prepend_after append_before
      prepend_around append_around
    ].freeze
    LOOP_CALLS = %w[
      each each_with_index each_with_object map collect flat_map times
      upto downto step loop
    ].freeze
    DYNAMIC_CALLS = %w[
      eval instance_eval class_eval module_eval
      instance_exec class_exec module_exec
      send public_send __send__
      define_method define_singleton_method method_missing
      const_get const_set remove_const alias_method
      alias_example_to alias_it_behaves_like_to
    ].freeze
    MOCK_CALLS = %w[
      allow allow_any_instance_of expect_any_instance_of
      double instance_double class_double object_double spy
      receive receive_messages have_received stub stub_chain
      stub_everything as_null_object
    ].freeze
    CONFIG_MIXIN_CALLS = %w[include extend prepend].freeze

    LIMITATIONS = [
      "Static Prism syntax inventory only; target Ruby/RSpec code is never loaded or executed.",
      "Presence, absence or shape of an inventory entry is not a claim of completeness and is not a formal proof.",
      "Shared groups and include sites are recorded as templates/sites and are not expanded or executed.",
      "Dynamic generation, metaprogramming, custom DSL aliases and gem configuration may add examples or behavior that static syntax alone cannot resolve.",
      "Hooks are recorded as gaps; their effects on examples, state and outcomes are not evaluated.",
      "Symlinks are skipped and never followed; files that cannot be read or parsed are reported through diagnostics."
    ].freeze

    module_function

    def scan(root)
      files = []
      global_diagnostics = []
      root_text = root.to_s

      if root_text.strip.empty?
        global_diagnostics << diagnostic("invalid_root", nil, "root path is empty", path: nil)
      else
        expanded = File.expand_path(root_text)
        begin
          stat = File.lstat(expanded)
          if stat.symlink?
            global_diagnostics << diagnostic("symlink_skipped", 1,
                                             "root is a symlink and is not followed", path: File.basename(expanded))
          elsif stat.directory?
            real_root = File.realpath(expanded)
            walk_directory(expanded, real_root, "", files, global_diagnostics)
          elsif stat.file?
            files << analyze_file(expanded, File.basename(expanded))
          else
            global_diagnostics << diagnostic("non_regular_skipped", 1,
                                             "root is not a regular file or directory", path: File.basename(expanded))
          end
        rescue SystemCallError => error
          global_diagnostics << diagnostic("path_error", 1,
                                           "cannot access root: #{error.class}", path: File.basename(expanded))
        end
      end

      files.sort_by! { |entry| entry.fetch("path").to_s }
      build_result(files, global_diagnostics)
    rescue StandardError => error
      fallback_diagnostics = [diagnostic("internal_error", 1,
                                         "inventory could not complete: #{error.class}", path: nil)]
      build_result([], fallback_diagnostics)
    end

    def walk_directory(directory, real_root, prefix, files, global_diagnostics)
      children = begin
        Dir.children(directory).sort
      rescue SystemCallError => error
        global_diagnostics << diagnostic("path_error", 1,
                                         "cannot list directory #{prefix.empty? ? '.' : prefix}: #{error.class}",
                                         path: prefix)
        return
      end

      children.each do |name|
        relative = prefix.empty? ? name : "#{prefix}/#{name}"
        absolute = File.join(directory, name)
        stat = begin
          File.lstat(absolute)
        rescue SystemCallError => error
          global_diagnostics << diagnostic("path_error", 1,
                                           "cannot stat entry: #{error.class}", path: relative)
          next
        end

        if stat.symlink?
          global_diagnostics << diagnostic("symlink_skipped", 1,
                                           "symlink is not followed", path: relative)
          next
        end

        if stat.directory?
          next if name == ".git"
          unless inside_root?(absolute, real_root)
            global_diagnostics << diagnostic("path_escape_skipped", 1,
                                             "directory resolves outside the scan root", path: relative)
            next
          end
          walk_directory(absolute, real_root, relative, files, global_diagnostics)
        elsif stat.file?
          next unless name.end_with?("_spec.rb")
          unless inside_root?(absolute, real_root)
            global_diagnostics << diagnostic("path_escape_skipped", 1,
                                             "file resolves outside the scan root", path: relative)
            next
          end
          files << analyze_file(absolute, relative.tr("\\", "/"))
        else
          global_diagnostics << diagnostic("non_regular_skipped", 1,
                                           "non-regular entry is not read", path: relative)
        end
      end
    end

    def inside_root?(absolute, real_root)
      real = File.realpath(absolute)
      left = real.tr("\\", "/")
      right = real_root.tr("\\", "/")
      if Gem.win_platform?
        left = left.downcase
        right = right.downcase
      end
      left == right || left.start_with?("#{right}/")
    rescue SystemCallError
      false
    end

    def analyze_file(absolute, relative)
      bytes = File.binread(absolute)
      sha256 = Digest::SHA256.hexdigest(bytes)
      source = bytes.dup.force_encoding(Encoding::UTF_8)

      unless source.valid_encoding?
        return base_file(relative, sha256, "unreadable", bytes,
                         [diagnostic("invalid_encoding", 1,
                                     "file is not valid UTF-8 and was not parsed", path: relative)])
      end

      parsed = begin
        Prism.parse(source, filepath: relative)
      rescue StandardError => error
        return base_file(relative, sha256, "partial", bytes,
                         [diagnostic("parse_error", 1,
                                     "Prism could not parse file: #{error.class}: #{error.message}", path: relative)])
      end

      parse_diagnostics = parsed.errors.map do |error|
        diagnostic("parse_error", error.location&.start_line || 1,
                   "Prism parse error: #{error.message}", path: relative,
                   end_line: error.location&.end_line)
      end

      analyzer = Analyzer.new(path: relative, source: source, sha256: sha256)
      result = analyzer.analyze(parsed.value)
      result["source_sha256"] = sha256
      result["bytes"] = bytes.bytesize
      result["line_count"] = bytes.count("\n") + (bytes.empty? || bytes.end_with?("\n") ? 0 : 1)
      result["status"] = parse_diagnostics.empty? ? "analyzed" : "partial"
      result["diagnostics"] = parse_diagnostics + result.fetch("diagnostics")
      result
    rescue SystemCallError, IOError => error
      base_file(relative, nil, "unreadable", nil,
                [diagnostic("read_error", 1, "file could not be read: #{error.class}", path: relative)])
    end

    def base_file(path, sha256, status, bytes, diagnostics)
      {
        "path" => path,
        "source_sha256" => sha256,
        "examples" => [],
        "diagnostics" => diagnostics,
        "groups" => [],
        "shared_groups" => [],
        "include_sites" => [],
        "hooks" => [],
        "dynamic_generation" => [],
        "subjects" => [],
        "expectations" => [],
        "configurations" => [],
        "matchers" => [],
        "unknowns" => [],
        "bytes" => bytes&.bytesize,
        "line_count" => bytes ? bytes.count("\n") + (bytes.empty? || bytes.end_with?("\n") ? 0 : 1) : nil,
        "status" => status
      }
    end

    def diagnostic(kind, line, message, path: nil, severity: "gap", end_line: nil)
      row = {
        "kind" => kind,
        "severity" => severity,
        "line" => line,
        "message" => message,
        "path" => path
      }
      row["end_line"] = end_line unless end_line.nil?
      row
    end

    def build_result(files, global_diagnostics)
      all_diagnostics = global_diagnostics + files.flat_map { |file| file.fetch("diagnostics") }
      all_unknowns = files.flat_map do |file|
        file.fetch("unknowns").map do |entry|
          entry.key?("path") ? entry : entry.merge("path" => file.fetch("path"))
        end
      end
      examples = files.flat_map { |file| file.fetch("examples") }
      groups = files.flat_map { |file| file.fetch("groups") }
      shared_groups = files.flat_map { |file| file.fetch("shared_groups") }
      include_sites = files.flat_map { |file| file.fetch("include_sites") }
      hooks = files.flat_map { |file| file.fetch("hooks") }
      dynamic = files.flat_map { |file| file.fetch("dynamic_generation") }
      expectations = files.flat_map { |file| file.fetch("expectations") }
      subjects = files.flat_map { |file| file.fetch("subjects") }
      matcher_names = files.flat_map { |file| file.fetch("matchers") }
      matcher_counts = Hash.new(0)
      expectations.each do |expectation|
        Array(expectation["matchers"]).each { |name| matcher_counts[name] += 1 }
      end
      matcher_counts = matcher_counts.sort.to_h

      counts = {
        "files" => files.length,
        "parsed_files" => files.count { |file| file["status"] == "analyzed" },
        "files_with_diagnostics" => files.count { |file| !file.fetch("diagnostics").empty? },
        "files_with_unknowns" => files.count { |file| !file.fetch("unknowns").empty? },
        "examples" => examples.length,
        "concrete_examples" => examples.count { |row| !row["template"] },
        "template_examples" => examples.count { |row| row["template"] },
        "pending" => examples.count { |row| row["pending"] },
        "skipped" => examples.count { |row| row["skipped"] },
        "focused" => examples.count { |row| row["focused"] },
        "implicit_subject_examples" => examples.count { |row| row["implicit_subject"] },
        "dynamic_examples" => examples.count { |row| row["dynamic"] },
        "groups" => groups.length,
        "shared_groups" => shared_groups.length,
        "include_sites" => include_sites.length,
        "unexpanded_include_sites" => include_sites.count { |row| !row["expanded"] },
        "hooks" => hooks.length,
        "dynamic_generation" => dynamic.length,
        "subjects" => subjects.length,
        "expectations" => expectations.length,
        "matchers" => matcher_counts.values.sum,
        "matcher_names" => matcher_names.uniq.sort,
        "matcher_counts" => matcher_counts,
        "diagnostics" => all_diagnostics.length,
        "unknowns" => all_unknowns.length,
        "parse_errors" => all_diagnostics.count { |row| row["kind"] == "parse_error" },
        "read_errors" => all_diagnostics.count { |row| %w[read_error path_error invalid_encoding].include?(row["kind"]) },
        "symlinks_skipped" => all_diagnostics.count { |row| row["kind"] == "symlink_skipped" }
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => "inventory_only",
        "mode" => "static_read_only",
        "complete" => false,
        "proof" => false,
        "execution" => {
          "target_code_executed" => false,
          "network_used" => false,
          "subprocesses" => 0
        },
        "parser" => {
          "name" => "prism",
          "version" => Prism::VERSION,
          "ruby_version" => RUBY_VERSION
        },
        "files" => files,
        "counts" => counts,
        "diagnostics" => all_diagnostics,
        "unknowns" => all_unknowns,
        "limitations" => LIMITATIONS
      }
    end

    # Prism AST walker.  It builds a deterministic static inventory without
    # invoking any target constant or method.
    class Analyzer
      attr_reader :diagnostics, :unknowns

      def initialize(path:, source:, sha256:)
        @path = path
        @source = source
        @sha256 = sha256
        @diagnostics = []
        @unknowns = []
        @groups = []
        @shared_groups = []
        @include_sites = []
        @hooks = []
        @dynamic_generation = []
        @subjects = []
        @examples = []
        @expectations = []
        @matchers = []
        @configurations = []
        @group_stack = []
        @example_stack = []
        @shared_stack = []
        @dynamic_stack = []
        @counters = Hash.new(0)
      end

      def analyze(program_node)
        walk(program_node) if program_node
        resolve_include_sites
        {
          "path" => @path,
          "source_sha256" => @sha256,
          "examples" => @examples,
          "diagnostics" => @diagnostics,
          "groups" => @groups,
          "shared_groups" => @shared_groups,
          "include_sites" => @include_sites,
          "hooks" => @hooks,
          "dynamic_generation" => @dynamic_generation,
          "subjects" => @subjects,
          "expectations" => @expectations,
          "configurations" => @configurations,
          "matchers" => @matchers.uniq.sort,
          "unknowns" => @unknowns
        }
      end

      private

      def walk(node, in_config: false)
        return if node.nil?

        case node
        when Prism::CallNode
          walk_call(node, in_config: in_config)
        when Prism::ForNode
          with_dynamic(node, "for") { walk_children(node, in_config: in_config) }
        when Prism::WhileNode
          with_dynamic(node, "while") { walk_children(node, in_config: in_config) }
        when Prism::UntilNode
          with_dynamic(node, "until") { walk_children(node, in_config: in_config) }
        else
          walk_children(node, in_config: in_config)
        end
      end

      def walk_children(node, in_config: false)
        node.child_nodes.compact.each { |child| walk(child, in_config: in_config) }
      end

      def walk_call(node, in_config: false)
        name = node.name.to_s
        args = call_args(node)

        if name == "configure" && rspec_receiver?(node)
          handle_configuration(node)
          return
        end

        if in_config && CONFIG_MIXIN_CALLS.include?(name) && configuration_receiver?(node.receiver)
          record_config_mixin(node, name, args)
          walk_children(node, in_config: true)
          return
        end

        if GROUP_CALLS.include?(name) && dsl_receiver?(node)
          handle_group(node, name, args, in_config: in_config)
          return
        end

        if SHARED_GROUP_CALLS.include?(name) && dsl_receiver?(node)
          handle_shared_group(node, name, args, in_config: in_config)
          return
        end

        if EXAMPLE_CALLS.include?(name) && dsl_receiver?(node)
          handle_example(node, name, args, in_config: in_config)
          return
        end

        if SHARED_INCLUDE_CALLS.include?(name) && dsl_receiver?(node)
          handle_include_site(node, name, args)
          return
        end

        if HOOK_CALLS.include?(name) && hook_receiver?(node, in_config: in_config)
          record_hook(node, name, args, in_config: in_config)
          walk_children(node, in_config: in_config)
          return
        end

        handle_subject_call(node, name, args) if %w[subject subject!].include?(name) && node.receiver.nil?

        if @example_stack.any? && node.receiver.nil? && %w[pending skip].include?(name)
          mark_example_modifier(node, name, args)
        end

        if @example_stack.any? && node.receiver.nil? && %w[is_expected its].include?(name)
          mark_implicit_subject(node, name)
        end

        if expectation_verb?(node)
          record_expectation(node, name)
        elsif @example_stack.any? && %w[should should_not].include?(name)
          record_should_expectation(node, name, args)
        end

        if custom_matcher_definition?(node)
          add_unknown("custom_matcher_definition", node.location.start_line,
                       "custom matcher definition is not interpreted statically", node: node)
        end

        if MOCK_CALLS.include?(name) && mock_call?(node)
          add_unknown("mock_or_stub", node.location.start_line,
                      "mock/stub call `#{name}` is outside static expectation extraction", node: node)
        end

        if LOOP_CALLS.include?(name) && loop_call?(node)
          with_dynamic(node, name) do
            walk_children(node, in_config: in_config)
          end
          return
        end

        if DYNAMIC_CALLS.include?(name) && dynamic_call?(node)
          record = with_dynamic(node, name) do
            walk_children(node, in_config: in_config)
          end
          add_unknown("dynamic_dispatch", node.location.start_line,
                      "dynamic call `#{name}` cannot be resolved statically", node: node)
          record
          return
        end

        walk_children(node, in_config: in_config)
      end

      def call_args(node)
        node.arguments&.arguments || []
      end

      def dsl_receiver?(node)
        receiver = node.receiver
        return true if receiver.nil? || receiver.is_a?(Prism::SelfNode)
        rspec_receiver?(node)
      end

      def rspec_receiver?(node)
        receiver = node.receiver
        return false if receiver.nil?
        slice = receiver.slice.to_s
        slice == "RSpec" || slice == "::RSpec"
      end

      def configuration_receiver?(receiver)
        return false if receiver.nil?
        receiver.is_a?(Prism::LocalVariableReadNode) || receiver.slice.to_s.match?(/\A(?:::)?RSpec\z/)
      end

      def hook_receiver?(node, in_config:)
        receiver = node.receiver
        return true if receiver.nil? || receiver.is_a?(Prism::SelfNode)
        return true if in_config
        receiver.slice.to_s.match?(/\A(?:::)?(?:RSpec\.)?(?:config|configuration|c)\z/)
      end

      def loop_call?(node)
        node.name.to_s == "loop" ? !node.block.nil? : !node.block.nil? && !node.receiver.nil?
      end

      def dynamic_call?(node)
        # Restrict common enumerable/dispatch helpers to actual calls; all
        # listed names are metaprogramming boundaries when seen in a spec.
        !node.receiver.nil? || DYNAMIC_CALLS.include?(node.name.to_s)
      end

      def mock_call?(node)
        receiver = node.receiver
        receiver.nil? || receiver.slice.to_s.match?(/\A(?:::)?RSpec\z/)
      end

      def expectation_verb?(node)
        return false unless %w[to not_to to_not].include?(node.name.to_s)
        receiver = node.receiver
        return false unless receiver.is_a?(Prism::CallNode)
        %w[expect is_expected].include?(receiver.name.to_s)
      end

      def custom_matcher_definition?(node)
        node.name.to_s == "define" && node.receiver && node.receiver.slice.to_s.include?("Matchers")
      end

      def handle_configuration(node)
        @configurations << {
          "id" => next_id("cfg", node.location.start_line),
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "block" => !node.block.nil?
        }
        add_diagnostic("configuration", node.location.start_line,
                       "RSpec.configure block is recorded but not evaluated statically",
                       end_line: node.location.end_line)
        if node.block
          walk(node.block, in_config: true)
        end
      end

      def record_config_mixin(node, name, args)
        raw_name = args.first
        value, dynamic = static_text(raw_name)
        record = {
          "id" => next_id("inc", node.location.start_line),
          "kind" => "config_#{name}",
          "name" => dynamic ? nil : value,
          "source" => raw_name&.slice,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "group_id" => current_group_id,
          "dynamic" => dynamic,
          "block" => !node.block.nil?,
          "expanded" => false,
          "shared_group_id" => nil,
          "configuration" => true
        }
        @include_sites << record
        add_diagnostic("include_site", node.location.start_line,
                       "RSpec configuration `#{name}` is recorded but not evaluated statically",
                       end_line: node.location.end_line)
        add_unknown("unexpanded_config_mixin", node.location.start_line,
                    "configuration `#{name}` may mix in helpers or examples at runtime", node: node)
      end

      def handle_group(node, name, args, in_config:)
        description, desc_source, desc_dynamic, meta_start = extract_group_signature(args, node)
        metadata = parse_metadata_args(args, meta_start, node)
        dynamic = !@dynamic_stack.empty?
        parent = @group_stack.last
        pending = name.start_with?("x") || metadata_truthy?(metadata["pending"]) ||
                  (parent && parent["pending"])
        skipped = metadata_truthy?(metadata["skip"]) || (parent && parent["skipped"])
        focused = name.start_with?("f") || metadata_truthy?(metadata["focus"]) ||
                  (parent && parent["focused"])
        full_description = ((@group_stack.map { |g| g["description"] } + [description]).compact)
                           .reject(&:empty?).join(" ")
        full_description = nil if full_description.empty?

        record = {
          "id" => next_id("g", node.location.start_line),
          "kind" => name,
          "description" => desc_dynamic ? nil : description,
          "description_source" => desc_source,
          "description_dynamic" => desc_dynamic,
          "full_description" => full_description,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "parent_id" => parent && parent["id"],
          "metadata" => metadata,
          "shared" => false,
          "template" => false,
          "pending" => !!pending,
          "skipped" => !!skipped,
          "focused" => !!focused,
          "dynamic" => dynamic,
          "block" => !node.block.nil?,
          "example_ids" => [],
          "subject_ids" => []
        }
        @groups << record
        if desc_dynamic
          add_unknown("dynamic_group_description", node.location.start_line,
                      "group description depends on runtime interpolation or expression",
                      node: node, example: false)
        end
        if dynamic
          mark_generated(record["id"])
          add_unknown("dynamic_group_generation", node.location.start_line,
                      "group definition is inside a dynamic structure and may be generated at runtime",
                      node: node, example: false)
        end
        if node.block.nil?
          add_diagnostic("missing_block", node.location.start_line,
                         "group `#{name}` has no static block")
        end

        @group_stack.push(record)
        begin
          walk(node.block, in_config: in_config) if node.block
        ensure
          @group_stack.pop
        end
      end

      def handle_shared_group(node, name, args, in_config:)
        shared_name, source, dynamic_name, meta_start = extract_shared_name(args, node)
        metadata = parse_metadata_args(args, meta_start, node)
        parent = @group_stack.last
        dynamic = !@dynamic_stack.empty?
        record = {
          "id" => next_id("sg", node.location.start_line),
          "kind" => name,
          "name" => dynamic_name ? nil : shared_name,
          "name_source" => source,
          "name_dynamic" => dynamic_name,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "parent_id" => parent && parent["id"],
          "metadata" => metadata,
          "shared" => true,
          "template" => true,
          "description" => dynamic_name ? nil : shared_name,
          "full_description" => dynamic_name ? nil : shared_name,
          "pending" => name.start_with?("x") || metadata_truthy?(metadata["pending"]) || !!(parent && parent["pending"]),
          "skipped" => metadata_truthy?(metadata["skip"]) || !!(parent && parent["skipped"]),
          "focused" => metadata_truthy?(metadata["focus"]) || !!(parent && parent["focused"]),
          "dynamic" => dynamic,
          "block" => !node.block.nil?,
          "example_ids" => []
        }
        @shared_groups << record
        add_diagnostic("shared_group", node.location.start_line,
                       "shared group `#{record['name'] || source || '(dynamic)'}` is recorded as a template and not expanded",
                       end_line: node.location.end_line)
        if dynamic_name
          add_unknown("dynamic_shared_group_name", node.location.start_line,
                      "shared group name is not a static literal", node: node, example: false)
        end
        if dynamic
          mark_generated(record["id"])
          add_unknown("dynamic_shared_group_generation", node.location.start_line,
                      "shared group definition is inside a dynamic structure", node: node, example: false)
        end
        if node.block.nil?
          add_diagnostic("missing_block", node.location.start_line,
                         "shared group `#{name}` has no static block")
        end

        @group_stack.push(record)
        @shared_stack.push(record)
        begin
          walk(node.block, in_config: in_config) if node.block
        ensure
          @shared_stack.pop
          @group_stack.pop
        end
      end

      def handle_include_site(node, name, args)
        shared_name, source, dynamic_name, meta_start = extract_shared_name(args, node)
        metadata = parse_metadata_args(args, meta_start, node)
        group = @group_stack.last
        record = {
          "id" => next_id("inc", node.location.start_line),
          "kind" => name,
          "name" => dynamic_name ? nil : shared_name,
          "name_source" => source,
          "name_dynamic" => dynamic_name,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "group_id" => group && group["id"],
          "metadata" => metadata,
          "dynamic" => dynamic_name || !@dynamic_stack.empty?,
          "block" => !node.block.nil?,
          "expanded" => false,
          "shared_group_id" => nil,
          "configuration" => false
        }
        @include_sites << record
        add_diagnostic("include_site", node.location.start_line,
                       "shared include site `#{name}` is recorded but not expanded",
                       end_line: node.location.end_line)
        add_unknown("unexpanded_shared_include", node.location.start_line,
                    "include site `#{name}` may contribute examples dynamically when RSpec runs", node: node)
        if dynamic_name
          add_unknown("dynamic_include_name", node.location.start_line,
                      "include site name is not a static literal", node: node)
        end
        if !@dynamic_stack.empty?
          mark_generated(record["id"])
        end
        if node.block
          walk(node.block, in_config: false)
        end
      end

      def handle_example(node, name, args, in_config:)
        description, desc_source, desc_dynamic, meta_start = extract_example_signature(args, node)
        metadata = parse_metadata_args(args, meta_start, node)
        group = @group_stack.last
        shared = @group_stack.reverse.find { |frame| frame["shared"] }
        parent_pending = group && group["pending"]
        parent_skipped = group && group["skipped"]
        parent_focused = group && group["focused"]
        dynamic = !@dynamic_stack.empty? || @group_stack.any? { |frame| frame["dynamic"] }

        pending = PENDING_EXAMPLE_CALLS.include?(name) || metadata_truthy?(metadata["pending"]) ||
                  parent_pending || node.block.nil?
        skipped = metadata_truthy?(metadata["skip"]) || parent_skipped
        focused = FOCUSED_EXAMPLE_CALLS.include?(name) || metadata_truthy?(metadata["focus"]) ||
                  parent_focused
        pending_reason = if metadata_truthy?(metadata["pending"]) && metadata["pending"].is_a?(String)
                           metadata["pending"]
                         elsif PENDING_EXAMPLE_CALLS.include?(name)
                           "pending example call `#{name}`"
                         elsif node.block.nil?
                           "example has no block"
                         end
        skipped_reason = metadata["skip"].is_a?(String) ? metadata["skip"] : nil

        full_description = ((@group_stack.map { |g| g["description"] } + [description]).compact)
                           .reject(&:empty?).join(" ")
        full_description = nil if full_description.empty?

        record = {
          "id" => next_id("ex", node.location.start_line),
          "definition_id" => nil,
          "path" => @path,
          "kind" => name,
          "call" => name,
          "description" => desc_dynamic ? nil : description,
          "description_source" => desc_source,
          "description_dynamic" => desc_dynamic,
          "full_description" => full_description,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "column" => node.location.start_column,
          "group_id" => group && group["id"],
          "group_path" => @group_stack.map { |g| g["description"] }.compact,
          "metadata" => metadata,
          "pending" => !!pending,
          "skipped" => !!skipped,
          "focused" => !!focused,
          "status" => "example",
          "pending_reason" => pending_reason,
          "skipped_reason" => skipped_reason,
          "template" => !shared.nil?,
          "in_shared_group" => !shared.nil?,
          "shared_group_id" => shared && shared["id"],
          "shared_group_name" => shared && (shared["name"] || shared["description"]),
          "dynamic" => !!dynamic,
          "block" => !node.block.nil?,
          "implicit_subject" => false,
          "implicit_subject_uses" => [],
          "matchers" => [],
          "matcher_names" => [],
          "expectation_ids" => [],
          "unknowns" => []
        }
        record["definition_id"] = record["id"]
        @examples << record
        group["example_ids"] << record["id"] if group && group["example_ids"]
        @example_stack.push(record)

        begin
          if desc_dynamic
            add_unknown("dynamic_example_description", node.location.start_line,
                        "example description depends on runtime interpolation or expression", node: node)
          end
          if dynamic
            mark_generated(record["id"])
            add_unknown("dynamic_example_generation", node.location.start_line,
                        "example definition is inside a dynamic structure and may be generated at runtime",
                        node: node)
          end
          if node.block.nil? && !PENDING_EXAMPLE_CALLS.include?(name) && !metadata_truthy?(metadata["pending"])
            add_diagnostic("pending_without_block", node.location.start_line,
                           "example has no block and is therefore statically pending")
          end

          walk(node.block, in_config: in_config) if node.block
        ensure
          @example_stack.pop
        end
        finalize_example(record)
      end

      def finalize_example(record)
        record["pending"] = true if record["pending"]
        record["skipped"] = true if record["skipped"]
        record["status"] = if record["skipped"]
                             "skipped"
                           elsif record["pending"]
                             "pending"
                           else
                             "example"
                           end
        record["matchers"] = record["matchers"].uniq
        record["matcher_names"] = record["matchers"].dup
      end

      def record_hook(node, name, args, in_config:)
        scope = extract_hook_scope(args)
        metadata = parse_metadata_args(args, 1, node)
        record = {
          "id" => next_id("hook", node.location.start_line),
          "kind" => name,
          "scope" => scope,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "group_id" => current_group_id,
          "configuration" => in_config,
          "metadata" => metadata,
          "dynamic" => !@dynamic_stack.empty?,
          "block" => !node.block.nil?
        }
        @hooks << record
        add_diagnostic("hook", node.location.start_line,
                       "hook `#{name}` (#{scope}) is recorded; hook effects are not evaluated statically",
                       end_line: node.location.end_line)
        record
      end

      def handle_subject_call(node, name, args)
        if @example_stack.any?
          mark_implicit_subject(node, name)
          return
        end
        first = args.first
        subject_name = "subject"
        if first.is_a?(Prism::SymbolNode) || first.is_a?(Prism::StringNode)
          value, dynamic = static_text(first)
          if !dynamic && value && !value.empty?
            subject_name = value
          end
        end
        record = {
          "id" => next_id("subj", node.location.start_line),
          "kind" => name,
          "name" => subject_name,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "group_id" => current_group_id,
          "block" => !node.block.nil?,
          "dynamic" => !@dynamic_stack.empty?
        }
        @subjects << record
        group = @group_stack.last
        group["subject_ids"] << record["id"] if group && group["subject_ids"]
      end

      def mark_example_modifier(node, name, args)
        example = @example_stack.last
        return unless example
        first = args.first
        reason = nil
        if first
          value, dynamic = static_text(first)
          reason = value if !dynamic && value
        end
        if name == "pending"
          example["pending"] = true
          example["pending_reason"] ||= reason || "pending call at line #{node.location.start_line}"
        else
          example["skipped"] = true
          example["skipped_reason"] ||= reason || "skip call at line #{node.location.start_line}"
        end
      end

      def mark_implicit_subject(node, kind)
        example = @example_stack.last
        return unless example
        example["implicit_subject"] = true
        entry = { "kind" => kind, "line" => node.location.start_line }
        example["implicit_subject_uses"] << entry unless example["implicit_subject_uses"].include?(entry)
      end

      def record_expectation(node, verb)
        example = @example_stack.last
        line = node.location.start_line
        args = call_args(node)
        matcher_node = args.first
        names, issue = extract_matcher_names(matcher_node)
        polarity = verb == "to" ? "positive" : "negative"
        receiver = node.receiver
        if receiver.is_a?(Prism::CallNode) && receiver.name.to_s == "is_expected"
          mark_implicit_subject(receiver, "is_expected")
        end
        if example.nil?
          add_unknown("expectation_outside_example", line,
                      "expectation appears outside a discovered example", node: node)
          return
        end

        if issue == :missing
          add_unknown("missing_matcher", line, "expectation has no statically visible matcher argument", node: node)
        elsif issue == :dynamic
          add_unknown("dynamic_matcher", line,
                      "matcher expression is not a direct static matcher call", node: node)
        end

        expectation = {
          "id" => next_id("exp", line),
          "line" => line,
          "end_line" => node.location.end_line,
          "example_id" => example["id"],
          "polarity" => polarity,
          "positive" => verb == "to",
          "matcher" => names.first,
          "matchers" => names,
          "source" => node.slice.to_s.lines.first.to_s.strip[0, 240]
        }
        @expectations << expectation
        example["expectation_ids"] << expectation["id"]
        names.each do |matcher_name|
          example["matchers"] << matcher_name unless example["matchers"].include?(matcher_name)
          @matchers << matcher_name
        end
      end

      def record_should_expectation(node, name, args)
        example = @example_stack.last
        return unless example
        if node.receiver.nil?
          mark_implicit_subject(node, name)
        end
        line = node.location.start_line
        matcher_node = args.first
        names, issue = extract_matcher_names(matcher_node)
        if issue == :missing
          add_unknown("missing_matcher", line, "should expectation has no statically visible matcher", node: node)
        elsif issue == :dynamic
          add_unknown("dynamic_matcher", line,
                      "should matcher expression is not a direct static matcher call", node: node)
        end
        polarity = name == "should" ? "positive" : "negative"
        expectation = {
          "id" => next_id("exp", line),
          "line" => line,
          "end_line" => node.location.end_line,
          "example_id" => example["id"],
          "polarity" => polarity,
          "positive" => name == "should",
          "matcher" => names.first,
          "matchers" => names,
          "source" => node.slice.to_s.lines.first.to_s.strip[0, 240]
        }
        @expectations << expectation
        example["expectation_ids"] << expectation["id"]
        names.each do |matcher_name|
          example["matchers"] << matcher_name unless example["matchers"].include?(matcher_name)
          @matchers << matcher_name
        end
      end

      def extract_matcher_names(node)
        return [[], :missing] if node.nil?

        case node
        when Prism::CallNode
          name = node.name.to_s
          if %w[and or].include?(name)
            names = []
            receiver = node.receiver
            child_names, issue = extract_matcher_names(receiver)
            names.concat(child_names)
            call_args(node).each do |arg|
              more, = extract_matcher_names(arg)
              names.concat(more)
            end
            names.uniq!
            return [names, names.empty? ? issue : nil]
          end
          return [[], :dynamic] if %w[send public_send __send__].include?(name)
          root = node
          root = root.receiver while root.receiver.is_a?(Prism::CallNode)
          return [[root.name.to_s], nil]
        when Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode,
             Prism::ConstantReadNode, Prism::ConstantPathNode
          [[], :dynamic]
        else
          [[], :dynamic]
        end
      end

      def extract_example_signature(args, node)
        description = nil
        source = nil
        dynamic = false
        meta_start = 0
        if args.any?
          first = args.first
          if first.is_a?(Prism::StringNode) || first.is_a?(Prism::InterpolatedStringNode) ||
             first.is_a?(Prism::ConstantReadNode) || first.is_a?(Prism::ConstantPathNode)
            description, dynamic = static_text(first)
            source = first.slice
            dynamic = true if description.nil?
            meta_start = 1
          else
            meta_start = 0
          end
        end
        [description, source, dynamic, meta_start]
      end

      def extract_group_signature(args, node)
        parts = []
        sources = []
        dynamic = false
        meta_start = 0
        args.each_with_index do |arg, index|
          if arg.is_a?(Prism::HashNode) || arg.is_a?(Prism::KeywordHashNode)
            meta_start = index
            break
          end
          if index == 0
            if arg.is_a?(Prism::SymbolNode) || description_node?(arg)
              value, is_dynamic = static_text(arg)
              parts << value unless value.nil?
              sources << arg.slice
              dynamic ||= is_dynamic || value.nil?
              meta_start = index + 1
            else
              meta_start = index
              break
            end
          elsif description_node?(arg)
            value, is_dynamic = static_text(arg)
            parts << value unless value.nil?
            sources << arg.slice
            dynamic ||= is_dynamic || value.nil?
            meta_start = index + 1
          else
            meta_start = index
            break
          end
        end
        desc = parts.join(" ")
        desc = nil if desc.empty? && !dynamic
        [desc, sources.join(", "), dynamic, meta_start]
      end

      def extract_shared_name(args, node)
        first = args.first
        return [nil, nil, false, 0] if first.nil?
        if first.is_a?(Prism::HashNode) || first.is_a?(Prism::KeywordHashNode)
          return [nil, nil, false, 0]
        end
        value, dynamic = static_text(first)
        dynamic = true if value.nil?
        [value, first.slice, dynamic, 1]
      end

      def description_node?(node)
        node.is_a?(Prism::StringNode) || node.is_a?(Prism::InterpolatedStringNode) ||
          node.is_a?(Prism::ConstantReadNode) || node.is_a?(Prism::ConstantPathNode) ||
          node.is_a?(Prism::SymbolNode) || node.is_a?(Prism::IntegerNode) ||
          node.is_a?(Prism::FloatNode) || node.is_a?(Prism::TrueNode) ||
          node.is_a?(Prism::FalseNode) || node.is_a?(Prism::NilNode)
      end

      def static_text(node)
        case node
        when Prism::StringNode, Prism::SymbolNode
          [node.unescaped.to_s, false]
        when Prism::ConstantReadNode, Prism::ConstantPathNode
          [node.slice.to_s, false]
        when Prism::IntegerNode, Prism::FloatNode
          [node.value.to_s, false]
        when Prism::TrueNode
          ["true", false]
        when Prism::FalseNode
          ["false", false]
        when Prism::NilNode
          ["nil", false]
        when Prism::InterpolatedStringNode
          if node.parts.all? { |part| part.is_a?(Prism::StringNode) }
            [node.parts.map(&:unescaped).join, false]
          else
            [node.slice.to_s, true]
          end
        else
          [nil, false]
        end
      end

      def parse_metadata_args(args, start_index, node)
        metadata = {}
        args[start_index..].to_a.each do |arg|
          case arg
          when Prism::KeywordHashNode, Prism::HashNode
            arg.elements.each do |element|
              if element.is_a?(Prism::AssocNode)
                key = static_metadata_key(element.key)
                if key
                  ok, value = literal_metadata_value(element.value)
                  metadata[key] = ok ? value : nil
                  unless ok
                    add_unknown("dynamic_metadata_value", element.location.start_line,
                                "metadata value for `#{key}` is not a static literal", node: element,
                                example: !@example_stack.empty?)
                  end
                else
                  add_unknown("dynamic_metadata_key", element.location.start_line,
                              "metadata key is not a static string or symbol", node: element,
                              example: !@example_stack.empty?)
                end
              elsif element.is_a?(Prism::AssocSplatNode)
                add_unknown("dynamic_metadata_splat", element.location.start_line,
                            "metadata hash splat is not statically enumerable", node: element,
                            example: !@example_stack.empty?)
              end
            end
          when Prism::SymbolNode
            metadata[arg.unescaped.to_s] = true
          when Prism::StringNode
            metadata[arg.unescaped.to_s] = true
          else
            add_unknown("dynamic_metadata_argument", arg.location.start_line,
                        "metadata argument is not a static symbol or hash", node: arg,
                        example: !@example_stack.empty?)
          end
        end
        metadata
      end

      def static_metadata_key(node)
        case node
        when Prism::SymbolNode, Prism::StringNode
          node.unescaped.to_s
        else
          nil
        end
      end

      def literal_metadata_value(node)
        case node
        when Prism::StringNode, Prism::SymbolNode
          [true, node.unescaped.to_s]
        when Prism::IntegerNode, Prism::FloatNode
          [true, node.value]
        when Prism::TrueNode
          [true, true]
        when Prism::FalseNode
          [true, false]
        when Prism::NilNode
          [true, nil]
        when Prism::InterpolatedStringNode
          if node.parts.all? { |part| part.is_a?(Prism::StringNode) }
            [true, node.parts.map(&:unescaped).join]
          else
            [false, nil]
          end
        when Prism::ArrayNode
          values = []
          node.elements.each do |element|
            return [false, nil] unless element.is_a?(Prism::StringNode) || element.is_a?(Prism::SymbolNode) ||
                                         element.is_a?(Prism::IntegerNode) || element.is_a?(Prism::FloatNode) ||
                                         element.is_a?(Prism::TrueNode) || element.is_a?(Prism::FalseNode) ||
                                         element.is_a?(Prism::NilNode) || element.is_a?(Prism::ArrayNode) ||
                                         element.is_a?(Prism::HashNode) || element.is_a?(Prism::KeywordHashNode)
            ok, value = literal_metadata_value(element)
            return [false, nil] unless ok
            values << value
          end
          [true, values]
        when Prism::HashNode, Prism::KeywordHashNode
          hash = {}
          node.elements.each do |element|
            return [false, nil] unless element.is_a?(Prism::AssocNode)
            key = static_metadata_key(element.key)
            return [false, nil] unless key
            ok, value = literal_metadata_value(element.value)
            return [false, nil] unless ok
            hash[key] = value
          end
          [true, hash]
        else
          [false, nil]
        end
      end

      def metadata_truthy?(value)
        !(value.nil? || value == false)
      end

      def extract_hook_scope(args)
        first = args.first
        value = if first.is_a?(Prism::SymbolNode) || first.is_a?(Prism::StringNode)
                  first.unescaped.to_s
                end
        case value
        when "each", "example", "example_group" then "example"
        when "all", "context" then "context"
        when "suite" then "suite"
        when nil then "example"
        else value
        end
      end

      def with_dynamic(node, construct)
        record = {
          "id" => next_id("dyn", node.location.start_line),
          "kind" => node.is_a?(Prism::CallNode) ? "call" : "control_flow",
          "construct" => construct,
          "line" => node.location.start_line,
          "end_line" => node.location.end_line,
          "inside_example" => !@example_stack.empty?,
          "group_id" => current_group_id,
          "generated_ids" => [],
          "message" => "dynamic structure `#{construct}` may generate or alter examples at runtime"
        }
        @dynamic_generation << record
        add_diagnostic("dynamic_generation", node.location.start_line,
                       record["message"], end_line: node.location.end_line)
        @dynamic_stack.push(record)
        begin
          yield
        ensure
          @dynamic_stack.pop
        end
        record
      end

      def mark_generated(id)
        @dynamic_stack.each do |record|
          record["generated_ids"] << id unless record["generated_ids"].include?(id)
        end
      end

      def resolve_include_sites
        by_name = @shared_groups.each_with_object({}) do |group, hash|
          next if group["name"].nil?
          (hash[group["name"]] ||= []) << group["id"]
        end
        @include_sites.each do |site|
          next if site["configuration"] || site["name"].nil?
          matches = by_name[site["name"]]
          site["shared_group_id"] = matches.first if matches && matches.length == 1
        end
      end

      def add_diagnostic(kind, line, message, end_line: nil)
        @diagnostics << Gen01Inventory.diagnostic(kind, line, message, path: @path,
                                                 severity: "gap", end_line: end_line)
      end

      def add_unknown(kind, line, message, node: nil, example: true)
        entry = {
          "kind" => kind,
          "line" => line,
          "message" => message,
          "path" => @path
        }
        if node
          entry["source"] = node.slice.to_s.lines.first.to_s.strip[0, 240]
        end
        @unknowns << entry
        if example && @example_stack.any?
          @example_stack.last["unknowns"] << entry.dup
        end
        @diagnostics << entry.merge("severity" => "unknown")
        entry
      end

      def current_group_id
        group = @group_stack.last
        group && group["id"]
      end

      def next_id(prefix, line)
        @counters[prefix] += 1
        "#{@path}:L#{line}:#{prefix}#{@counters[prefix]}"
      end
    end
  end
end
