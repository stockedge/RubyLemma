# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "prism"

module RailsFormal
  EXTRACTOR_VERSION = "0.1.0"
  EVIDENCE_CLASSES = %w[normative test_expectation enforced_constraint implementation_rule observation hypothesis].freeze
  EVIDENCE_DISPOSITIONS = %w[extracted uninterpreted unsupported not_scanned].freeze
  SOURCE_CLASSES = %w[rspec minitest database rbs implementation documentation observation configuration other].freeze
  CALLBACK_NAMES = %w[
    before_action after_action around_action prepend_before_action append_before_action
    skip_before_action skip_after_action skip_around_action
    before_validation after_validation before_save around_save after_save
    before_create after_create around_create before_update after_update around_update
    before_destroy after_destroy around_destroy after_commit after_rollback
    after_initialize after_find after_touch rescue_from
  ].freeze
  ASSOCIATION_NAMES = %w[belongs_to has_one has_many has_and_belongs_to_many].freeze
  ROUTE_VERBS = %w[get post put patch delete options head root].freeze
  ROUTE_GROUPS = %w[namespace scope constraints resources resource member collection concern].freeze
  JOB_DSL_NAMES = %w[queue_as queue_name retry_on discard_on around_perform before_enqueue after_enqueue].freeze
  MIGRATION_COLUMN_TYPES = %w[
    string text integer bigint float decimal numeric boolean datetime timestamp date time binary json jsonb
    references belongs_to uuid
  ].freeze
  MIGRATION_OPERATIONS = %w[
    add_column remove_column change_column rename_column add_index remove_index
    add_foreign_key remove_foreign_key add_reference remove_reference add_timestamps remove_timestamps
    enable_extension disable_extension rename_table drop_table change_table
  ].freeze

  class EvidenceExtractor
    attr_reader :root

    def initialize(root: Dir.pwd, rspec_translator_path: File.expand_path("../../tools/rspec_to_quint.rb", __dir__))
      @root = File.expand_path(root)
      @commit = git("rev-parse", "HEAD").strip
      @rspec_translator_path = File.expand_path(rspec_translator_path)
    end

    def extract(paths)
      sources = paths.map { |path| File.expand_path(path, root) }.uniq.sort
      evidence = []
      coverage = []
      sources.each do |path|
        relative = path.delete_prefix("#{root}/")
        source_class = source_class_for(relative)
        unless File.file?(path)
          coverage << { "source" => relative, "source_class" => source_class,
                        "status" => "not_scanned", "disposition" => "not_scanned",
                        "reason" => "not_a_file",
                        "disposition_counts" => { "extracted" => 0, "uninterpreted" => 0,
                                                  "unsupported" => 0, "not_scanned" => 1 } }
          next
        end
        start = evidence.length
        begin
          diagnostics = case relative
          when %r{(^|/)(spec|test)/.*_spec\.rb\z}, /_spec\.rb\z/
            extract_rspec(path, relative, evidence)
          when %r{(^|/)test/.*_test\.rb\z}, /_test\.rb\z/
            extract_minitest(path, relative, evidence)
          when %r{(^|/)(?:spec/(?:rails_helper|spec_helper)\.rb|spec/support/.*\.rb|test/test_helper\.rb|test/support/.*\.rb)\z}
            extract_helper(path, relative, evidence)
          when %r{(^|/)test/replay_rails_scenario\.rb\z}
            extract_schema(path, relative, evidence) +
              [{ "line" => 1, "construct" => "Rails replay harness", "disposition" => "uninterpreted",
                 "reason" => "schema declarations are extracted, but replay harness semantics are not interpreted" }]
          when %r{(^|/)config/routes\.rb\z}
            extract_routes(path, relative, evidence)
          when %r{(^|/)db/.*\.sql\z}
            extract_sql_schema(path, relative, evidence)
          when %r{(^|/)db/migrate/.*\.rb\z}
            extract_migration(path, relative, evidence)
          when %r{(^|/)db/schema\.rb\z}
            extract_schema(path, relative, evidence)
          when %r{(^|/)config/application\.rb\z}
            extract_schema(path, relative, evidence) +
              [{ "line" => 1, "construct" => "Rails application configuration", "disposition" => "uninterpreted",
                 "reason" => "database declarations are extracted, but the complete Rails configuration DSL is not interpreted" }]
          when %r{(^|/)app/jobs/.*\.rb\z}
            extract_job(path, relative, evidence)
          when %r{(^|/)app/helpers/.*\.rb\z}
            extract_helper(path, relative, evidence)
          when %r{(^|/)app/(models|policies|controllers|services|verified|effects)/.*\.rb\z}
            extract_model(path, relative, evidence)
          when /\.rbs\z/
            extract_rbs(path, relative, evidence)
          when %r{(^|/)(Gemfile\.lock|gems\.locked)\z}
            extract_lockfile(path, relative, evidence)
          when /\.md\z/
            extract_requirements(path, relative, evidence)
          when /\.json\z/
            extract_observation(path, relative, evidence)
            []
          else
            coverage << { "source" => relative, "source_class" => source_class,
                          "status" => "not_scanned", "disposition" => "not_scanned",
                          "reason" => "no_extractor",
                          "disposition_counts" => { "extracted" => 0, "uninterpreted" => 0,
                                                    "unsupported" => 0, "not_scanned" => 1 } }
            next
          end
          diagnostics = diagnostics.map do |diagnostic|
            diagnostic.merge("disposition" => diagnostic.fetch("disposition", "unsupported"))
          end
          source_evidence = evidence.drop(start)
          semantically_supported = source_evidence.count do |item|
            item.dig("data", "semantic_status") != "unsupported"
          end
          status = if diagnostics.empty?
                     "supported"
                   elsif !source_evidence.empty? && semantically_supported.zero?
                     "unsupported"
                   else
                     "partial"
                   end
          disposition = disposition_for(status, diagnostics)
          coverage << { "source" => relative, "source_class" => source_class, "status" => status,
                        "disposition" => disposition,
                        "evidence_count" => source_evidence.length,
                        "assertion_count" => source_evidence.count { |item| item.fetch("class") == "test_expectation" },
                        "evidence_kinds" => source_evidence.group_by { |item| item.fetch("kind") }.transform_values(&:length),
                        "uninterpreted_construct_count" => diagnostics.length,
                        "uninterpreted_only_count" => diagnostics.count { |item| item.fetch("disposition") == "uninterpreted" },
                        "unsupported_construct_count" => diagnostics.count { |item| item.fetch("disposition") == "unsupported" },
                        "diagnostic_count" => diagnostics.length,
                        "disposition_counts" => {
                          "extracted" => source_evidence.length,
                          "uninterpreted" => diagnostics.count { |item| item.fetch("disposition") == "uninterpreted" },
                          "unsupported" => diagnostics.count { |item| item.fetch("disposition") == "unsupported" },
                          "not_scanned" => 0
                        },
                        "construct_inventory" => diagnostics.group_by { |item| item.fetch("construct") }
                          .transform_values(&:length),
                        "unsupported_constructs" => diagnostics }
        rescue StandardError => error
          evidence.slice!(start..)
          coverage << { "source" => relative, "source_class" => source_class,
                        "status" => "failed_closed", "disposition" => "unsupported",
                        "reason" => error.message,
                        "evidence_count" => 0,
                        "assertion_count" => 0,
                        "uninterpreted_construct_count" => 1,
                        "uninterpreted_only_count" => 0,
                        "unsupported_construct_count" => 1,
                        "diagnostic_count" => 1,
                        "disposition_counts" => { "extracted" => 0, "uninterpreted" => 0,
                                                  "unsupported" => 1, "not_scanned" => 0 },
                        "unsupported_constructs" => [{ "line" => 1, "construct" => "extractor_failure",
                                                       "reason" => error.message,
                                                       "disposition" => "unsupported" }] }
        end
      end
      sorted_evidence = evidence.sort_by do |item|
        [item.fetch("source").fetch("path"), item.fetch("source").fetch("line"), item.fetch("id")]
      end
      {
        "schema_version" => 1,
        "extractor_version" => EXTRACTOR_VERSION,
        "repository" => { "commit" => @commit },
        "sources" => sources.map { |path| source_manifest(path) },
        "evidence" => sorted_evidence,
        "coverage" => coverage.sort_by { |item| item.fetch("source") },
        "extraction_summary" => extraction_summary(coverage, sorted_evidence)
      }
    end

    private

    def git(*args)
      stdout, _stderr, status = Open3.capture3("git", "-C", root, *args)
      status.success? ? stdout : "unknown"
    end

    def source_manifest(path)
      relative = path.delete_prefix("#{root}/")
      exists = File.file?(path)
      { "path" => relative, "source_class" => source_class_for(relative),
        "sha256" => exists ? Digest::SHA256.file(path).hexdigest : nil,
        "line_count" => exists ? File.foreach(path).count : nil }
    end

    def source_class_for(relative)
      case relative
      when %r{(^|/)(spec|test)/.*_spec\.rb\z}, /_spec\.rb\z/ then "rspec"
      when %r{(^|/)test/.*_test\.rb\z}, /_test\.rb\z/ then "minitest"
      when %r{(^|/)db/.*\.(sql|rb)\z} then "database"
      when /\.rbs\z/ then "rbs"
      when %r{(^|/)(?:spec/(?:rails_helper|spec_helper)\.rb|spec/support/.*\.rb|test/test_helper\.rb|test/support/.*\.rb)\z} then "configuration"
      when %r{(^|/)(Gemfile\.lock|gems\.locked)\z} then "configuration"
      when %r{(^|/)app/.*\.rb\z} then "implementation"
      when /\.md\z/ then "documentation"
      when /\.json\z/ then "observation"
      when %r{(^|/)config/.*\.rb\z} then "configuration"
      else "other"
      end
    end

    def disposition_for(status, diagnostics)
      return "not_scanned" if status == "not_scanned"
      return "unsupported" if status == "failed_closed"
      return "extracted" if diagnostics.empty?

      dispositions = diagnostics.map { |item| item.fetch("disposition") }.uniq
      return "unsupported" if dispositions.include?("unsupported")
      return "uninterpreted" if dispositions.include?("uninterpreted")

      "extracted"
    end

    def extraction_summary(coverage, evidence)
      by_class = coverage.group_by { |row| row.fetch("source_class") }.transform_values do |rows|
        {
          "sources" => rows.length,
          "extracted" => rows.count { |row| row.fetch("disposition") == "extracted" },
          "uninterpreted" => rows.count { |row| row.fetch("disposition") == "uninterpreted" },
          "unsupported" => rows.count { |row| row.fetch("disposition") == "unsupported" },
          "not_scanned" => rows.count { |row| row.fetch("disposition") == "not_scanned" },
          "evidence" => rows.sum { |row| row.fetch("evidence_count", 0) },
          "assertions" => rows.sum { |row| row.fetch("assertion_count", 0) }
        }
      end
      {
        "source_classes" => SOURCE_CLASSES.to_h { |name| [name, by_class.fetch(name, {
          "sources" => 0, "extracted" => 0, "uninterpreted" => 0, "unsupported" => 0,
          "not_scanned" => 0, "evidence" => 0, "assertions" => 0
        })] },
        "dispositions" => EVIDENCE_DISPOSITIONS.to_h do |disposition|
          [disposition, coverage.count { |row| row.fetch("disposition") == disposition }]
        end,
        "evidence_classes" => EVIDENCE_CLASSES.to_h do |klass|
          [klass, evidence.count { |item| item.fetch("class") == klass }]
        end,
        "assertions" => evidence.count { |item| item.fetch("class") == "test_expectation" }
      }
    end

    def add(evidence, path, relative, line, kind, klass, statement, data = {}, column: nil, ast_path: nil)
      source = { "path" => relative, "line" => line, "commit" => @commit,
                 "sha256" => Digest::SHA256.file(path).hexdigest }
      source["column"] = column unless column.nil?
      source["ast_path"] = ast_path unless ast_path.nil?
      item = {
        "kind" => kind,
        "class" => klass,
        "statement" => statement,
        "data" => data,
        "source" => source,
        "extractor" => { "name" => "rails_formal", "version" => EXTRACTOR_VERSION,
                         "method" => kind }
      }
      item["id"] = Digest::SHA256.hexdigest(JSON.generate(item))[0, 24]
      evidence << item
    end

    def extract_rspec(path, relative, evidence)
      stdout, stderr, status = Open3.capture3("ruby", @rspec_translator_path, "--format", "extraction", path, chdir: root)
      unless status.success?
        # Preserve expectations even when the DSL projection fails closed.  The
        # source is still useful evidence, but its status must remain unsupported.
        unlowered = extract_rspec_unlowered(path, relative, evidence)
        return [{
          "line" => 1, "construct" => "rspec_extraction_failure", "disposition" => "unsupported",
          "reason" => "RSpec projection failed closed; #{unlowered} source expectation(s) preserved without lowering: #{stderr.strip}"
        }]
      end

      document = JSON.parse(stdout)
      unless document["format"] == "rails-rspec-extraction/v1" && document.dig("validation", "status") == "valid"
        unlowered = extract_rspec_unlowered(path, relative, evidence)
        return [{
          "line" => 1, "construct" => "rspec_extraction_validation_failure", "disposition" => "unsupported",
          "reason" => "RSpec AST->IR->Quint validation failed; #{unlowered} source expectation(s) preserved without lowering: " \
                      "#{Array(document.dig('validation', 'issues')).join('; ')}"
        }]
      end
      examples = document.fetch("examples").to_h { |example| [example.fetch("name"), example] }
      document.fetch("scenarios").each do |scenario|
        example = examples.fetch(scenario.fetch("name"))
        scenario.fetch("actions").each_with_index do |action, index|
          action_record = example.fetch("actions").fetch(index)
          expectation = example.fetch("expectations").find { |item| item.fetch("action_index") == index }
          kind = action.fetch("type")
          data = {
            "scenario" => scenario.fetch("name"),
            "action_index" => index,
            "evaluation_order" => index,
            "action" => action,
            "spec_path" => relative,
            "source_line_is_example_start" => false,
            "ast_ir_action_type" => action_record.fetch("type"),
            "ast_ir_source" => action_record.fetch("source")
          }
          if expectation
            data.merge!(
              "matcher" => expectation.fetch("matcher"),
              "positive" => expectation.fetch("positive"),
              "expected" => expectation.fetch("expected"),
              "actual" => expectation.fetch("actual"),
              "phase" => expectation.fetch("phase"),
              "evaluation" => expectation.fetch("evaluation"),
              "expected_provenance" => expectation.fetch("expected_provenance"),
              "actual_provenance" => expectation.fetch("actual_provenance"),
              "preserved_on_failure" => expectation.fetch("preserved_on_failure")
            )
          end
          statement = if expectation
                        "#{scenario.fetch('name')}: #{expectation.fetch('actual').fetch('source')} " \
                          "#{expectation.fetch('positive') ? 'eq' : 'not eq'} " \
                          "#{expectation.fetch('expected').fetch('source')}"
                      else
                        "#{scenario.fetch('name')}: #{kind}"
                      end
          add(evidence, path, relative, action_record.dig("source", "line"),
              "rspec_#{kind}", "test_expectation", statement, data,
              column: action_record.dig("source", "column"))
        end
      end
      []
    end

    # Failure-tolerant source extraction for RSpec files outside the verified
    # DSL subset.  It records the actual expression and expected matcher chain
    # independently, marks them unsupported, and never claims lowering.
    def extract_rspec_unlowered(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("RSpec source has Prism syntax errors") unless parsed.success?

      order = 0
      visit = lambda do |node|
        if node.is_a?(Prism::CallNode) && %i[to not_to to_not].include?(node.name)
          expect_call = node.receiver
          if expect_call.is_a?(Prism::CallNode) && expect_call.name == :expect && expect_call.receiver.nil?
            matcher = node.arguments&.arguments&.first
            chain = []
            current = matcher
            while current.is_a?(Prism::CallNode)
              chain.unshift(
                "name" => current.name.to_s,
                "arguments" => (current.arguments&.arguments || []).map(&:slice)
              )
              current = current.receiver
            end
            if chain.empty?
              chain << { "name" => "dynamic_matcher", "arguments" => [matcher&.slice].compact }
            end
            actual = if expect_call.block
                       { "kind" => "block", "source" => expect_call.block.slice }
                     else
                       argument = expect_call.arguments&.arguments&.first
                       { "kind" => "expression", "source" => argument&.slice }
                     end
            base = chain.first
            expected = if base.fetch("name") == "eq"
                         { "kind" => "literal", "source" => base.fetch("arguments").first,
                           "value" => base.fetch("arguments").first }
                       elsif base.fetch("name") == "change"
                         { "kind" => "change_chain", "chain" => chain.drop(1) }
                       else
                         { "kind" => "matcher_arguments", "arguments" => base.fetch("arguments") }
                       end
            add(evidence, path, relative, node.location.start_line, "rspec_#{base.fetch('name')}",
                "test_expectation", node.slice,
                { "matcher" => base.fetch("name"), "chain" => chain.map { |item| item.fetch("name") },
                  "actual" => actual, "expected" => expected,
                  "evaluation_order" => order, "phase" => "post_state",
                  "semantic_status" => "unsupported", "expected_provenance" => "source_ast",
                  "actual_provenance" => "source_ast", "preserved_on_failure" => true },
                column: node.location.start_column)
            order += 1
          end
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(parsed.value)
      order
    end

    def extract_minitest(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("Minitest source has Prism syntax errors") unless parsed.success?

      supported = %i[assert assert_equal assert_not_equal refute refute_equal assert_includes
                     refute_includes assert_nil refute_nil assert_empty refute_empty assert_raises
                     assert_instance_of assert_kind_of assert_operator assert_predicate]
      source_text = File.read(path)
      if source_text.match?(/def assert_eq\(expected, actual, msg\).*?return if expected == actual/m)
        supported << :assert_eq
      end
      if source_text.match?(/def assert_true\(cond, msg\).*?return if cond/m)
        supported << :assert_true
      end
      diagnostics = []
      evaluation_order = 0
      visit = lambda do |node|
        if node.is_a?(Prism::DefNode)
          add(evidence, path, relative, node.location.start_line, "method_source", "implementation_rule",
              "#{node.name} helper body captured as source; semantics not lowered",
              { "name" => node.name.to_s, "source_text" => node.slice, "semantic_lowering" => "not_performed" })
          diagnostics << { "line" => node.location.start_line, "construct" => "method_body",
                           "disposition" => "uninterpreted",
                           "reason" => "preserved verbatim; helper behavior is not proven by extraction" }
        end
        if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name.to_s.match?(/\A(?:assert|refute)/)
          args = node.arguments&.arguments || []
          supported_assertion = supported.include?(node.name)
          if node.name == :assert_raises
            classes = minitest_exception_classes(args)
            supported_assertion &&= node.block.is_a?(Prism::BlockNode) && !classes.empty? &&
                                    classes.all? { |arg| arg.is_a?(Prism::ConstantReadNode) || arg.is_a?(Prism::ConstantPathNode) }
          end
          expected_actual = minitest_expectation_parts(node.name, args, node)
          data = {
            "matcher" => node.name.to_s,
            "arguments" => args.map(&:slice),
            "expected" => expected_actual.fetch("expected"),
            "actual" => expected_actual.fetch("actual"),
            "evaluation_order" => evaluation_order,
            "phase" => expected_actual.fetch("phase"),
            "evaluation" => expected_actual.fetch("evaluation"),
            "expected_provenance" => "source_ast",
            "actual_provenance" => "source_ast",
            "preserved_on_failure" => true,
            "semantic_status" => supported_assertion ? "supported" : "unsupported"
          }
          add(evidence, path, relative, node.location.start_line, "minitest_#{node.name}", "test_expectation",
              node.slice, data, column: node.location.start_column)
          evaluation_order += 1
          unless supported_assertion
            diagnostics << { "line" => node.location.start_line, "construct" => node.name.to_s,
                             "disposition" => "unsupported",
                             "reason" => "unsupported_minitest_assertion; expectation preserved but no lowering" }
          end
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(parsed.value)
      diagnostics
    end

    def minitest_exception_classes(args)
      args.last.is_a?(Prism::StringNode) ? args[0...-1] : args
    end

    # Independent expected/actual projection for Minitest assertions.  A
    # missing or unknown argument becomes an explicit `unavailable` value
    # instead of silently substituting the observed value.
    def minitest_expectation_parts(name, args, node)
      source = ->(index) { args[index] ? args[index].slice : nil }
      case name.to_sym
      when :assert_equal, :assert_not_equal, :refute_equal
        { "expected" => { "role" => "expected", "source" => source.call(0) },
          "actual" => { "role" => "actual", "source" => source.call(1) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_includes, :refute_includes
        { "expected" => { "role" => "collection", "source" => source.call(0) },
          "actual" => { "role" => "object", "source" => source.call(1) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_nil, :refute_nil, :assert_empty, :refute_empty, :assert, :refute
        { "expected" => { "role" => name.to_s.start_with?("refute") ? "refutation" : "truth",
                          "source" => nil },
          "actual" => { "role" => "actual", "source" => source.call(0) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_instance_of, :assert_kind_of
        { "expected" => { "role" => "class", "source" => source.call(0) },
          "actual" => { "role" => "actual", "source" => source.call(1) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_raises
        classes = minitest_exception_classes(args).map(&:slice)
        { "expected" => { "role" => classes.size > 1 ? "exception_classes" : "exception_class",
                          "source" => classes.empty? ? nil : classes.join(", ") },
          "actual" => { "role" => "block", "source" => node.block&.slice },
          "phase" => "in_flight", "evaluation" => in_flight_evaluation }
      when :assert_operator
        { "expected" => { "role" => "operator_and_rhs", "source" => args[1, 2]&.map(&:slice)&.join(", ") },
          "actual" => { "role" => "lhs", "source" => source.call(0) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_predicate
        { "expected" => { "role" => "predicate", "source" => source.call(1) },
          "actual" => { "role" => "actual", "source" => source.call(0) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_eq
        { "expected" => { "role" => "expected", "source" => source.call(0) },
          "actual" => { "role" => "actual", "source" => source.call(1) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      when :assert_true
        { "expected" => { "role" => "truth", "source" => "true" },
          "actual" => { "role" => "actual", "source" => source.call(0) },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      else
        { "expected" => { "role" => "unknown", "source" => nil },
          "actual" => { "role" => "unknown", "source" => node.slice },
          "phase" => "post_state", "evaluation" => post_state_evaluation }
      end
    end

    def post_state_evaluation
      { "phase" => "post_state", "pre_state" => false, "in_flight" => false,
        "post_state" => true, "raises" => false }
    end

    def in_flight_evaluation
      { "phase" => "in_flight", "pre_state" => false, "in_flight" => true,
        "post_state" => false, "raises" => true }
    end

    def extract_schema(path, relative, evidence)
      return extract_sql_schema(path, relative, evidence) if relative.end_with?(".sql")

      table = nil
      lines = File.readlines(path)
      diagnostics = []
      lines.each_with_index do |line, zero_index|
        number = zero_index + 1
        recognized = false
        if (match = line.match(/create_table\s+(?::|["'])([a-zA-Z_][\w]*)["']?/))
          recognized = true
          table = match[1]
          add(evidence, path, relative, number, "table", "enforced_constraint", "table #{table}", { "table" => table })
        elsif (match = line.match(/t\.(string|integer|bigint|float|decimal|numeric|boolean|datetime|timestamp|date|time|text|binary|json|jsonb|references|uuid)\s+(?::|["'])([a-zA-Z_][\w]*)["']?(.*)/))
          recognized = true
          attrs = match[3]
          column = match[1] == "references" ? "#{match[2]}_id" : match[2]
          data = { "table" => table, "type" => match[1], "column" => column,
                   "null" => attrs.include?("null: false") ? false : nil,
                   "default" => attrs[/default:\s*([^,]+)/, 1]&.strip }
          add(evidence, path, relative, number, "column", "enforced_constraint",
              "#{table}.#{column} #{match[1]}", data)
          if match[1] == "references" && attrs.include?("foreign_key: true")
            add(evidence, path, relative, number, "foreign_key", "enforced_constraint",
                "#{table}.#{column} references #{match[2]}",
                { "table" => table, "column" => column, "references" => match[2] })
          end
        elsif (match = line.match(/t\.index\s+(.+)/))
          recognized = true
          body = match[1]
          columns = if (list = body[/\[([^\]]+)\]/, 1])
                      list.split(",").map { |item| item.strip.delete_prefix(":").delete('"').delete("'") }
                    elsif (single = body.match(/\A\s*(?::|["'])([a-zA-Z_][\w]*)/))
                      [single[1]]
                    else
                      []
                    end
          add(evidence, path, relative, number, "index", "enforced_constraint", "index on #{table}",
              { "table" => table, "columns" => columns, "definition" => line.strip,
                "unique" => body.include?("unique: true") })
        elsif line.match?(/t\.timestamps\b/)
          recognized = true
          %w[created_at updated_at].each do |column|
            add(evidence, path, relative, number, "column", "enforced_constraint", "#{table}.#{column} datetime",
                { "table" => table, "type" => "datetime", "column" => column, "null" => false })
          end
        elsif (match = line.match(/add_index\s+:([\w]+),\s*(.+)/))
          recognized = true
          definition_lines = lines[zero_index, 8] || [line]
          definition = definition_lines.take_while.with_index { |part, index| index.zero? || !part.include?("if_not_exists:") }
          add(evidence, path, relative, number, "index", "enforced_constraint", "index on #{match[1]}",
              { "table" => match[1], "definition" => definition.join.strip,
                "unique" => definition.join.include?("unique: true") })
        elsif (match = line.match(/add_foreign_key\s+:([\w]+),\s+:([\w]+)/))
          recognized = true
          add(evidence, path, relative, number, "foreign_key", "enforced_constraint",
              "#{match[1]} references #{match[2]}", { "table" => match[1], "references" => match[2] })
        end
        if !recognized && line.match?(/(?:\.|\b)(?:send|public_send|__send__|eval|instance_eval|class_eval|module_eval|define_method|define_singleton_method|method_missing)\b/)
          diagnostics << { "line" => number, "construct" => "dynamic_ruby", "disposition" => "unsupported",
                           "reason" => "dynamic Ruby in schema source is not interpreted" }
        elsif !recognized && line.match?(/\bt\.[a-z_]+|\badd_(?:index|foreign_key)\b/)
          diagnostics << { "line" => number, "construct" => line.strip, "disposition" => "unsupported",
                           "reason" => "unsupported schema DSL call" }
        elsif !recognized && line.match?(/\A\s*(?:add_[a-z_]+|create_table|change_table)\b/)
          diagnostics << { "line" => number, "construct" => line.strip, "disposition" => "unsupported",
                           "reason" => "unsupported schema DSL call" }
        end
      end
      diagnostics
    end

    def extract_sql_schema(path, relative, evidence)
      table = nil
      source = File.read(path)
      statements = []
      source.to_enum(:scan, /[^;]+;/).each { statements << [Regexp.last_match[0], Regexp.last_match.begin(0)] }
      statements.each do |statement, start_offset|
        statement = statement.strip
        number = source[0...start_offset].count("\n") + 1
        if (match = statement.match(/\ACREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?["`]?([\w]+)["`]?\s*\((.*)\)/im))
          table = match[1]
          add(evidence, path, relative, number, "table", "enforced_constraint", "table #{table}", { "table" => table })
          match[2].split(/,(?![^()]*\))/).each do |definition|
            if (column = definition.match(/\A\s*["`]?([\w]+)["`]?\s+(INTEGER|TEXT|VARCHAR(?:\(\d+\))?|BOOLEAN|DATE|DATETIME|REAL)\b(.*)/i))
              tail = column[3]
              add(evidence, path, relative, number, "column", "enforced_constraint", "#{table}.#{column[1]} #{column[2]}",
                  { "table" => table, "column" => column[1], "type" => column[2].downcase,
                    "null" => tail.match?(/\bNOT\s+NULL\b/i) ? false : nil,
                    "default" => tail[/\bDEFAULT\s+([^, ]+)/i, 1],
                    "primary_key" => tail.match?(/\bPRIMARY\s+KEY\b/i),
                    "unique" => tail.match?(/\bUNIQUE\b/i),
                    "auto_increment" => tail.match?(/\bAUTOINCREMENT\b/i) })
              if tail.match?(/\b(?:CHECK|REFERENCES|COLLATE|GENERATED)\b/i)
                @sql_diagnostics ||= {}
                (@sql_diagnostics[relative] ||= []) << { "line" => number, "construct" => tail.strip,
                                                          "disposition" => "unsupported",
                                                          "reason" => "unsupported SQL column constraint" }
              end
            elsif (foreign = definition.match(/FOREIGN\s+KEY\s*\(([^)]+)\)\s+REFERENCES\s+["`]?([\w]+)["`]?/i))
              add(evidence, path, relative, number, "foreign_key", "enforced_constraint", "foreign key references #{foreign[2]}",
                  { "table" => table, "columns" => foreign[1].split(",").map(&:strip), "references" => foreign[2] })
            else
              @sql_diagnostics ||= {}
              (@sql_diagnostics[relative] ||= []) << { "line" => number, "construct" => definition.strip,
                                                        "disposition" => "unsupported",
                                                        "reason" => "unsupported SQL column or table constraint" }
            end
          end
        elsif (match = statement.match(/\ACREATE\s+(UNIQUE\s+)?INDEX\s+(?:IF\s+NOT\s+EXISTS\s+)?["`]?([\w]+)["`]?\s+ON\s+["`]?([\w]+)["`]?\s*\(([^)]+)\)/i))
          add(evidence, path, relative, number, "index", "enforced_constraint", "index #{match[2]}",
              { "name" => match[2], "table" => match[3], "columns" => match[4].split(",").map(&:strip),
                "unique" => !match[1].nil? })
        else
          # Preserve the location and fail the source coverage closed for unparsed DDL.
          @sql_diagnostics ||= {}
          (@sql_diagnostics[relative] ||= []) << { "line" => number, "construct" => statement.strip,
                                                    "disposition" => "unsupported",
                                                    "reason" => "unsupported SQL schema statement" }
        end
      end
      consumed_end = statements.empty? ? 0 : statements.last[1] + statements.last[0].length
      trailing = source[consumed_end..].to_s.strip
      unless trailing.empty?
        @sql_diagnostics ||= {}
        (@sql_diagnostics[relative] ||= []) << { "line" => source[0...consumed_end].count("\n") + 1,
                                                  "construct" => trailing,
                                                  "disposition" => "unsupported",
                                                  "reason" => "unsupported unterminated SQL statement" }
      end
      @sql_diagnostics&.delete(relative) || []
    end

    def extract_ruby_source(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("Ruby source has Prism syntax errors") unless parsed.success?

      diagnostics = []
      visit = lambda do |node|
        if node.is_a?(Prism::DefNode)
          add(evidence, path, relative, node.location.start_line, "method_source", "implementation_rule",
              "#{node.name} method body captured as source; semantics not lowered",
              { "name" => node.name.to_s, "source_text" => node.slice, "semantic_lowering" => "not_performed" })
          diagnostics << { "line" => node.location.start_line, "construct" => "method_body",
                           "disposition" => "uninterpreted",
                           "reason" => "preserved verbatim; semantics are not proven by extraction" }
        end
        node.child_nodes.compact.each { |child| visit.call(child) }
      end
      visit.call(parsed.value)
      diagnostics
    end

    def extract_model(path, relative, evidence)
      start = evidence.length
      source = File.read(path)
      parsed = Prism.parse(source)
      raise("Ruby source has Prism syntax errors") unless parsed.success?

      File.foreach(path).with_index(1) do |line, number|
        stripped = line.strip
        kind, klass = case stripped
                      when /\A(validates|validate)\b/ then ["validation", "implementation_rule"]
                      when /\A(belongs_to|has_one|has_many|has_and_belongs_to_many)\b/ then ["association", "implementation_rule"]
                      when /\Aenum\b/ then ["enum", "implementation_rule"]
                      end
        add(evidence, path, relative, number, kind, klass, stripped) if kind
      end
      diagnostics = []
      structurally_recognized_nodes = %w[Prism::ProgramNode Prism::ClassNode Prism::ModuleNode Prism::DefNode Prism::CallNode]
      recognized_calls = %w[validates validate enum scope attr_reader attr_writer attr_accessor] +
                         ASSOCIATION_NAMES + CALLBACK_NAMES
      visit = lambda do |node, ast_path|
        if node.is_a?(Prism::DefNode)
          add(evidence, path, relative, node.location.start_line, "method_source", "implementation_rule",
              "#{node.name} method body captured as source; semantics not lowered",
              { "name" => node.name.to_s, "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "construct" => "method_body",
                           "column" => node.location.start_column, "ast_path" => ast_path,
                           "disposition" => "uninterpreted",
                           "reason" => "preserved verbatim; no general Ruby-to-property interpretation" }
        elsif node.is_a?(Prism::CallNode) && node.receiver.nil? && CALLBACK_NAMES.include?(node.name.to_s)
          add(evidence, path, relative, node.location.start_line, "callback", "implementation_rule",
              node.slice,
              { "callback" => node.name.to_s,
                "arguments" => (node.arguments&.arguments || []).map(&:slice),
                "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "callback:#{node.name}", "node_type" => node.class.name,
                           "ast_path" => ast_path, "disposition" => "uninterpreted",
                           "reason" => "callback declaration inventoried; callback semantics are not lowered" }
        elsif node.is_a?(Prism::CallNode) && !recognized_calls.include?(node.name.to_s)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "call:#{node.name}", "node_type" => node.class.name, "ast_path" => ast_path,
                           "disposition" => "unsupported",
                           "reason" => "Ruby call is inventoried but not semantically lowered" }
        end
        unless structurally_recognized_nodes.include?(node.class.name)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "ast:#{node.class.name}", "node_type" => node.class.name,
                           "ast_path" => ast_path, "disposition" => "uninterpreted",
                           "reason" => "Prism AST node is inventoried but not interpreted" }
        end
        node.child_nodes.compact.each_with_index do |child, index|
          visit.call(child, ast_path + ["#{child.class.name}[#{index}]"])
        end
      end
      visit.call(parsed.value, [parsed.value.class.name])
      if evidence.length == start && diagnostics.empty?
        diagnostics << { "line" => 1, "construct" => "no_recognized_model_construct",
                         "disposition" => "uninterpreted",
                         "reason" => "source parsed but no supported model declaration or method was extracted" }
      end
      diagnostics
    end

    def extract_rbs(path, relative, evidence)
      diagnostics = []
      File.foreach(path).with_index(1) do |line, number|
        stripped = line.strip
        next if stripped.empty? || stripped.start_with?("#") || stripped == "end"

        if stripped.match?(/\A(?:def|attr_reader|attr_accessor)\s/)
          add(evidence, path, relative, number, "signature", "implementation_rule", stripped)
        else
          diagnostics << { "line" => number, "construct" => "rbs_declaration",
                           "disposition" => "uninterpreted",
                           "reason" => "non-signature RBS declaration is inventoried but not interpreted" }
        end
      end
      diagnostics
    end

    def literal_source(node)
      return nil unless node

      if node.is_a?(Prism::StringNode) || node.is_a?(Prism::SymbolNode)
        node.unescaped
      end
    end

    def extract_routes(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("Ruby route source has Prism syntax errors") unless parsed.success?

      diagnostics = []
      extracted = 0
      visit = lambda do |node|
        if node.is_a?(Prism::CallNode)
          name = node.name.to_s
          if name == "draw"
            if node.block
              node.block.child_nodes.compact.each { |child| visit.call(child) }
            else
              diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                               "construct" => "route_draw_without_block", "disposition" => "unsupported",
                               "reason" => "routes.draw without a block cannot be inventoried" }
            end
            return
          end
          if ROUTE_VERBS.include?(name)
            args = node.arguments&.arguments || []
            positional = args.reject { |arg| arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode) }
            keyword = args.find { |arg| arg.is_a?(Prism::KeywordHashNode) || arg.is_a?(Prism::HashNode) }
            path_node = name == "root" ? nil : positional[0]
            target_node = if name == "root"
                            positional[0]
                          else
                            assoc = keyword&.elements&.find do |element|
                              element.is_a?(Prism::AssocNode) && literal_source(element.key) == "to"
                            end
                            assoc&.value || positional[1]
                          end
            path_value = name == "root" ? "/" : literal_source(path_node)
            target_value = literal_source(target_node)
            controller, action = target_value ? target_value.split("#", 2) : [nil, nil]
            add(evidence, path, relative, node.location.start_line, "route", "implementation_rule",
                node.slice,
                { "verb" => name == "root" ? "GET" : name.upcase, "path" => path_value,
                  "target" => target_value, "controller" => controller, "action" => action,
                  "path_source" => path_node&.slice, "target_source" => target_node&.slice,
                  "arguments" => args.map(&:slice), "source_text" => node.slice,
                  "semantic_lowering" => "not_performed" },
                column: node.location.start_column)
            extracted += 1
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "route_semantics", "disposition" => "uninterpreted",
                             "reason" => "route declaration inventoried; dispatch semantics are not lowered" }
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => path_value.nil? ? "dynamic_route_path" : "dynamic_route_target",
                             "disposition" => "unsupported",
                             "reason" => "route path or target is not a literal string/symbol" } if path_value.nil? || target_value.nil?
            node.block&.child_nodes&.compact&.each { |child| visit.call(child) }
            return
          end
          if ROUTE_GROUPS.include?(name)
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "route_group:#{name}", "disposition" => "unsupported",
                             "reason" => "route grouping or macro expansion is not lowered" }
            node.block&.child_nodes&.compact&.each { |child| visit.call(child) }
            return
          end
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "call:#{name}", "node_type" => node.class.name,
                           "disposition" => "unsupported",
                           "reason" => "route DSL call is not recognized" }
          node.child_nodes.compact.each { |child| visit.call(child) }
        else
          node.child_nodes.compact.each { |child| visit.call(child) }
        end
      end
      visit.call(parsed.value)
      if extracted.zero? && diagnostics.empty?
        diagnostics << { "line" => 1, "construct" => "no_recognized_route_construct",
                         "disposition" => "uninterpreted",
                         "reason" => "source parsed but no supported route declaration was extracted" }
      end
      diagnostics
    end

    def extract_job(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("Ruby job source has Prism syntax errors") unless parsed.success?

      diagnostics = []
      extracted = 0
      visit = lambda do |node, ast_path|
        case node
        when Prism::ClassNode, Prism::ModuleNode
          kind = node.is_a?(Prism::ClassNode) ? "class" : "module"
          name = node.constant_path.slice
          superclass = node.respond_to?(:superclass) ? node.superclass&.slice : nil
          statement = "#{kind} #{name}#{superclass ? " < #{superclass}" : ''}"
          add(evidence, path, relative, node.location.start_line, "job_class", "implementation_rule",
              statement,
              { "name" => name, "kind" => kind, "superclass" => superclass,
                "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "job_class", "node_type" => node.class.name,
                           "ast_path" => ast_path, "disposition" => "uninterpreted",
                           "reason" => "job declaration inventoried; ActiveJob execution semantics are not lowered" }
          extracted += 1
        when Prism::DefNode
          name = node.name.to_s
          add(evidence, path, relative, node.location.start_line, "method_source", "implementation_rule",
              "#{name} method body captured as source; semantics not lowered",
              { "name" => name, "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "method_body", "ast_path" => ast_path,
                           "disposition" => "uninterpreted",
                           "reason" => "preserved verbatim; job method semantics are not lowered" }
          extracted += 1
        when Prism::CallNode
          name = node.name.to_s
          if node.receiver.nil? && JOB_DSL_NAMES.include?(name)
            add(evidence, path, relative, node.location.start_line, "job_configuration", "implementation_rule",
                node.slice,
                { "call" => name, "arguments" => (node.arguments&.arguments || []).map(&:slice),
                  "source_text" => node.slice, "semantic_lowering" => "not_performed" },
                column: node.location.start_column, ast_path: ast_path)
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "job_configuration:#{name}", "ast_path" => ast_path,
                             "disposition" => "uninterpreted",
                             "reason" => "job configuration inventoried; queuing/retry semantics are not lowered" }
            extracted += 1
          elsif !%w[require require_relative].include?(name)
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "call:#{name}", "node_type" => node.class.name, "ast_path" => ast_path,
                             "disposition" => "unsupported",
                             "reason" => "job call is inventoried but not semantically lowered" }
          end
        end
        node.child_nodes.compact.each_with_index do |child, index|
          visit.call(child, ast_path + ["#{child.class.name}[#{index}]"])
        end
      end
      visit.call(parsed.value, [parsed.value.class.name])
      if extracted.zero? && diagnostics.empty?
        diagnostics << { "line" => 1, "construct" => "no_recognized_job_construct",
                         "disposition" => "uninterpreted",
                         "reason" => "source parsed but no supported job declaration was extracted" }
      end
      diagnostics
    end

    def extract_helper(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("Ruby helper source has Prism syntax errors") unless parsed.success?

      diagnostics = []
      extracted = 0
      visit = lambda do |node, ast_path|
        if node.is_a?(Prism::DefNode)
          name = node.name.to_s
          add(evidence, path, relative, node.location.start_line, "method_source", "implementation_rule",
              "#{name} method body captured as source; semantics not lowered",
              { "name" => name, "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "method_body", "ast_path" => ast_path,
                           "disposition" => "uninterpreted",
                           "reason" => "preserved verbatim; helper method semantics are not lowered" }
          extracted += 1
          return
        elsif node.is_a?(Prism::ModuleNode) || node.is_a?(Prism::ClassNode)
          kind = node.is_a?(Prism::ModuleNode) ? "module" : "class"
          name = node.constant_path.slice
          add(evidence, path, relative, node.location.start_line, "helper_#{kind}", "implementation_rule",
              "#{kind} #{name}",
              { "name" => name, "kind" => kind, "source_text" => node.slice,
                "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          extracted += 1
        elsif node.is_a?(Prism::CallNode) && !node.receiver.is_a?(Prism::CallNode)
          name = node.name.to_s
          dynamic = %w[
            eval instance_eval class_eval module_eval send public_send __send__
            define_method define_singleton_method method_missing
          ].include?(name)
          add(evidence, path, relative, node.location.start_line, "helper_configuration", "implementation_rule",
              node.slice,
              { "call" => name, "arguments" => (node.arguments&.arguments || []).map(&:slice),
                "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => dynamic ? "dynamic_ruby:#{name}" : "helper_call:#{name}",
                           "ast_path" => ast_path,
                           "disposition" => dynamic ? "unsupported" : "uninterpreted",
                           "reason" => dynamic ? "dynamic Ruby in helper/support source is not interpreted" :
                                                 "helper/support DSL call inventoried; semantics are not lowered" }
          extracted += 1
        end
        node.child_nodes.compact.each_with_index do |child, index|
          visit.call(child, ast_path + ["#{child.class.name}[#{index}]"])
        end
      end
      visit.call(parsed.value, [parsed.value.class.name])
      if extracted.zero? && diagnostics.empty?
        diagnostics << { "line" => 1, "construct" => "no_recognized_helper_construct",
                         "disposition" => "uninterpreted",
                         "reason" => "source parsed but no supported helper declaration was extracted" }
      end
      diagnostics
    end

    def index_columns_from_arguments(args)
      arg = args[1] || args[0]
      return [] unless arg

      if arg.is_a?(Prism::ArrayNode)
        arg.elements.map { |element| literal_source(element) || element.slice }
      elsif (literal = literal_source(arg))
        [literal]
      else
        [arg.slice]
      end
    end

    def extract_migration(path, relative, evidence)
      parsed = Prism.parse_file(path)
      raise("Ruby migration source has Prism syntax errors") unless parsed.success?

      diagnostics = []
      extracted = 0
      version = File.basename(relative, ".rb")[/\A\d+/]
      visit = lambda do |node, ast_path, table_context|
        next_context = table_context
        if node.is_a?(Prism::ClassNode)
          name = node.constant_path.slice
          superclass = node.superclass&.slice
          add(evidence, path, relative, node.location.start_line, "migration", "enforced_constraint",
              "class #{name}#{superclass ? " < #{superclass}" : ''}",
              { "name" => name, "superclass" => superclass, "version" => version,
                "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "migration_class", "ast_path" => ast_path,
                           "disposition" => "uninterpreted",
                           "reason" => "migration class inventoried; migration execution semantics are not lowered" }
          extracted += 1
        elsif node.is_a?(Prism::DefNode)
          name = node.name.to_s
          add(evidence, path, relative, node.location.start_line, "method_source", "implementation_rule",
              "#{name} method body captured as source; semantics not lowered",
              { "name" => name, "source_text" => node.slice, "semantic_lowering" => "not_performed" },
              column: node.location.start_column, ast_path: ast_path)
          diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                           "construct" => "method_body", "ast_path" => ast_path,
                           "disposition" => "uninterpreted",
                           "reason" => "preserved verbatim; migration method semantics are not lowered" }
          extracted += 1
        elsif node.is_a?(Prism::CallNode)
          name = node.name.to_s
          receiver_slice = node.receiver&.slice
          args = node.arguments&.arguments || []
          if node.receiver.nil? && name == "create_table"
            table = literal_source(args.first)
            add(evidence, path, relative, node.location.start_line, "table", "enforced_constraint",
                "table #{table}",
                { "table" => table, "definition" => node.slice, "source_text" => node.slice,
                  "semantic_lowering" => "not_performed" },
                column: node.location.start_column, ast_path: ast_path)
            next_context = table if table
            extracted += 1
          elsif receiver_slice == "t"
            if MIGRATION_COLUMN_TYPES.include?(name)
              column = literal_source(args.first)
              attrs = args[1]&.slice.to_s
              column_name = name == "references" ? "#{column}_id" : column
              add(evidence, path, relative, node.location.start_line, "column", "enforced_constraint",
                  "#{table_context}.#{column_name} #{name}",
                  { "table" => table_context, "type" => name, "column" => column_name,
                    "null" => attrs.include?("null: false") ? false : nil,
                    "source_text" => node.slice, "semantic_lowering" => "not_performed" },
                  column: node.location.start_column, ast_path: ast_path)
              extracted += 1
              if name == "references" && attrs.include?("foreign_key: true")
                add(evidence, path, relative, node.location.start_line, "foreign_key", "enforced_constraint",
                    "#{table_context}.#{column_name} references #{column}",
                    { "table" => table_context, "column" => column_name, "references" => column,
                      "source_text" => node.slice, "semantic_lowering" => "not_performed" },
                    column: node.location.start_column, ast_path: ast_path)
              end
            elsif name == "timestamps"
              %w[created_at updated_at].each do |column|
                add(evidence, path, relative, node.location.start_line, "column", "enforced_constraint",
                    "#{table_context}.#{column} datetime",
                    { "table" => table_context, "type" => "datetime", "column" => column,
                      "null" => false, "source_text" => node.slice, "semantic_lowering" => "not_performed" },
                    column: node.location.start_column, ast_path: ast_path)
              end
              extracted += 1
            elsif name == "index"
              columns = index_columns_from_arguments(args)
              add(evidence, path, relative, node.location.start_line, "index", "enforced_constraint",
                  "index on #{table_context}",
                  { "table" => table_context, "columns" => columns, "definition" => node.slice,
                    "unique" => node.slice.include?("unique: true"), "source_text" => node.slice,
                    "semantic_lowering" => "not_performed" },
                  column: node.location.start_column, ast_path: ast_path)
              extracted += 1
            else
              diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                               "construct" => "migration_column:#{name}", "ast_path" => ast_path,
                               "disposition" => "unsupported",
                               "reason" => "migration table column DSL call is not recognized" }
            end
          elsif node.receiver.nil? && MIGRATION_OPERATIONS.include?(name)
            data = { "operation" => name, "arguments" => args.map(&:slice), "source_text" => node.slice,
                     "semantic_lowering" => "not_performed" }
            if name == "add_index"
              table_name = literal_source(args[0])
              columns = index_columns_from_arguments(args)
              unique = node.slice.include?("unique: true")
              data["table"] = table_name
              data["columns"] = columns
              data["unique"] = unique
              add(evidence, path, relative, node.location.start_line, "index", "enforced_constraint",
                  "index on #{table_name}",
                  { "table" => table_name, "columns" => columns, "definition" => node.slice,
                    "unique" => unique, "source_text" => node.slice,
                    "semantic_lowering" => "not_performed" },
                  column: node.location.start_column, ast_path: ast_path)
            end
            add(evidence, path, relative, node.location.start_line, "migration_operation", "enforced_constraint",
                node.slice, data, column: node.location.start_column, ast_path: ast_path)
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "migration_operation:#{name}", "ast_path" => ast_path,
                             "disposition" => "uninterpreted",
                             "reason" => "migration operation inventoried; schema mutation semantics are not lowered" }
            extracted += 1
          elsif node.receiver.nil? && name == "execute"
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "migration_operation:execute", "ast_path" => ast_path,
                             "disposition" => "unsupported",
                             "reason" => "arbitrary SQL execution in a migration is not interpreted" }
          elsif node.receiver.nil? && !%w[require require_relative].include?(name)
            diagnostics << { "line" => node.location.start_line, "column" => node.location.start_column,
                             "construct" => "call:#{name}", "node_type" => node.class.name, "ast_path" => ast_path,
                             "disposition" => "unsupported",
                             "reason" => "migration call is inventoried but not semantically lowered" }
          end
        end
        node.child_nodes.compact.each_with_index do |child, index|
          visit.call(child, ast_path + ["#{child.class.name}[#{index}]"], next_context)
        end
      end
      visit.call(parsed.value, [parsed.value.class.name], nil)
      if extracted.zero? && diagnostics.empty?
        diagnostics << { "line" => 1, "construct" => "no_recognized_migration_construct",
                         "disposition" => "uninterpreted",
                         "reason" => "source parsed but no supported migration construct was extracted" }
      end
      diagnostics
    end

    def extract_lockfile(path, relative, evidence)
      diagnostics = []
      section = nil
      extracted = 0
      File.readlines(path, chomp: true).each_with_index do |line, index|
        number = index + 1
        next if line.strip.empty?

        if line.match?(/\A[A-Z][A-Z ]+\z/)
          section = line.strip
          add(evidence, path, relative, number, "lockfile_section", "enforced_constraint", section,
              { "section" => section, "source_text" => line })
          extracted += 1
          next
        end

        case section
        when "GEM", "PATH", "GIT"
          if (match = line.match(/\A    ([A-Za-z0-9_.-]+) \(([^)]+)\)\z/))
            add(evidence, path, relative, number, "lockfile_dependency", "enforced_constraint",
                "#{match[1]} (#{match[2]})",
                { "name" => match[1], "version" => match[2], "section" => section, "source_text" => line })
            extracted += 1
          elsif (match = line.match(/\A      ([A-Za-z0-9_.-]+)(?: \(([^)]*)\))?\z/))
            add(evidence, path, relative, number, "lockfile_dependency_edge", "enforced_constraint",
                line.strip,
                { "name" => match[1], "constraint" => match[2], "section" => section, "source_text" => line })
            extracted += 1
          elsif (match = line.match(/\A  (remote|specs|revision|branch|tag|path|glob):\s*(.*)\z/))
            add(evidence, path, relative, number, "lockfile_source_metadata", "enforced_constraint",
                line.strip,
                { "key" => match[1], "value" => match[2], "section" => section, "source_text" => line })
            extracted += 1
          else
            diagnostics << { "line" => number, "construct" => "unsupported_lockfile_line",
                             "disposition" => "unsupported",
                             "reason" => "line in #{section} section is not a recognized lockfile entry" }
          end
        when "PLATFORMS"
          if line.match?(/\A  \S+\z/)
            add(evidence, path, relative, number, "lockfile_platform", "enforced_constraint", line.strip,
                { "platform" => line.strip, "source_text" => line })
            extracted += 1
          else
            diagnostics << { "line" => number, "construct" => "unsupported_lockfile_line",
                             "disposition" => "unsupported", "reason" => "unsupported PLATFORMS entry" }
          end
        when "DEPENDENCIES"
          if (match = line.match(/\A  ([A-Za-z0-9_.-]+!?)(?: \(([^)]*)\))?\z/))
            add(evidence, path, relative, number, "lockfile_top_level_dependency", "enforced_constraint",
                line.strip,
                { "name" => match[1], "constraint" => match[2], "source_text" => line })
            extracted += 1
          else
            diagnostics << { "line" => number, "construct" => "unsupported_lockfile_line",
                             "disposition" => "unsupported", "reason" => "unsupported DEPENDENCIES entry" }
          end
        when "BUNDLED WITH"
          if line.match?(/\A   \S+\z/)
            add(evidence, path, relative, number, "lockfile_metadata", "enforced_constraint", line.strip,
                { "key" => "bundled_with", "value" => line.strip, "source_text" => line })
            extracted += 1
          else
            diagnostics << { "line" => number, "construct" => "unsupported_lockfile_line",
                             "disposition" => "unsupported", "reason" => "unsupported BUNDLED WITH entry" }
          end
        when "RUBY VERSION"
          if line.match?(/\A   ruby\s+\S+/)
            add(evidence, path, relative, number, "lockfile_metadata", "enforced_constraint", line.strip,
                { "key" => "ruby_version", "value" => line.strip.delete_prefix("ruby").strip, "source_text" => line })
            extracted += 1
          else
            diagnostics << { "line" => number, "construct" => "unsupported_lockfile_line",
                             "disposition" => "unsupported", "reason" => "unsupported RUBY VERSION entry" }
          end
        when "CHECKSUMS"
          if (match = line.match(/\A  ([A-Za-z0-9_.-]+) \(([^)]+)\)\s+(.+)\z/))
            add(evidence, path, relative, number, "lockfile_checksum", "enforced_constraint", line.strip,
                { "name" => match[1], "version" => match[2], "checksum" => match[3], "source_text" => line })
            extracted += 1
          else
            diagnostics << { "line" => number, "construct" => "unsupported_lockfile_line",
                             "disposition" => "unsupported", "reason" => "unsupported CHECKSUMS entry" }
          end
        else
          diagnostics << { "line" => number, "construct" => section ? "unsupported_lockfile_section" : "lockfile_content_before_section",
                           "disposition" => "unsupported",
                           "reason" => section ? "unsupported lockfile section #{section}" : "content before the first lockfile section" }
        end
      end
      if extracted.zero? && diagnostics.empty?
        diagnostics << { "line" => 1, "construct" => "no_recognized_lockfile_dependency",
                         "disposition" => "uninterpreted",
                         "reason" => "lockfile parsed but no dependency entry was extracted" }
      end
      diagnostics
    end

    def extract_requirements(path, relative, evidence)
      diagnostics = []
      content = File.read(path)
      add(evidence, path, relative, 1, "requirement_document_source", "hypothesis",
          "natural-language document preserved verbatim; no requirement was inferred",
          { "source_text" => content, "approval" => "unreviewed" }) unless content.empty?
      File.foreach(path).with_index(1) do |line, number|
        match = line.match(/\bREQ:([A-Z0-9_.-]+)\s+(.+)/)
        next unless match

        add(evidence, path, relative, number, "requirement", "normative", match[2].strip,
            { "requirement_id" => match[1], "approval" => "unreviewed" })
      end
      diagnostics << { "line" => 1, "construct" => "natural_language_document",
                       "disposition" => "uninterpreted",
                       "reason" => "unstructured prose is retained but not interpreted" } unless content.empty?
      diagnostics
    end

    def extract_observation(path, relative, evidence)
      parsed = JSON.parse(File.read(path))
      raise("JSON file is not a recognized runtime observation") unless parsed.is_a?(Hash) && parsed["result"]

      add(evidence, path, relative, 1, "runtime_observation", "observation", parsed["result"], parsed)
    end
  end
end
