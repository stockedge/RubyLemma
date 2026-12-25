#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require "prism"
require_relative "../rails_example/app/effects/rails_effect_contract"

module RSpecToQuint
  class Error < StandardError; end
  MAX_NAT = 10**12
  EXTRACTION_FORMAT = "rails-rspec-extraction/v1"
  EXTRACTOR_VERSION = "0.1.0"

  def self.parse(path)
    parse_internal(path, extraction: nil).first
  end

  # Extract the source-level expectation IR independently from the Quint
  # projection.  The expected literal and the actual expression are kept in
  # separate fields, so a failing runtime observation can never overwrite the
  # expected value.  This is deliberately a *separate* document shape: the
  # Quint/JSON scenario format is consumed by the Lean IR checker and must not
  # grow unchecked fields.
  def self.extract(path)
    extraction = []
    document, extraction = parse_internal(path, extraction: extraction)
    result = {
      "format" => EXTRACTION_FORMAT,
      "extractor" => { "name" => "rspec_to_quint", "version" => EXTRACTOR_VERSION },
      "source" => {
        "path" => path,
        "sha256" => Digest::SHA256.file(path).hexdigest
      },
      "scenarios" => document.fetch("scenarios"),
      "examples" => extraction
    }
    result["validation"] = validate_extraction(result)
    result
  end

  # Per-case AST -> IR -> Quint consistency check.  Any altered expectation
  # value, swapped actual/expected, missing source span, or unprojectable
  # expectation is rejected.
  def self.validate_extraction(document)
    issues = []
    issues << "unexpected extraction format" unless document["format"] == EXTRACTION_FORMAT
    scenarios = document.fetch("scenarios")
    examples = document.fetch("examples")
    scenario_by_name = scenarios.to_h { |scenario| [scenario.fetch("name"), scenario] }
    issues << "duplicate extraction example names" unless examples.map { |example| example.fetch("name") }.uniq.length == examples.length

    cases = examples.map do |example|
      case_issues = []
      scenario = scenario_by_name[example.fetch("name")]
      case_issues << "extraction example has no matching scenario" unless scenario
      actions = scenario ? scenario.fetch("actions") : []
      records = example.fetch("actions")
      if records.length != actions.length
        case_issues << "extraction action count differs from scenario"
      end
      expectations = example.fetch("expectations")
      expectations.each do |expectation|
        action_index = expectation.fetch("action_index")
        action = actions[action_index]
        unless action && action.fetch("type") == expectation.fetch("action_type")
          case_issues << "expectation #{expectation.fetch('index')} does not point at its IR action"
          next
        end
        if action.fetch("value") != expectation.fetch("expected").fetch("value")
          case_issues << "expectation #{expectation.fetch('index')} expected value differs from IR action"
        end
        case_issues << "expectation #{expectation.fetch('index')} lost its actual expression" if expectation.fetch("actual").fetch("source").to_s.empty?
        case_issues << "expectation #{expectation.fetch('index')} lost failure preservation" unless expectation["preserved_on_failure"] == true
        case_issues << "expectation #{expectation.fetch('index')} has a non-positive source line" unless expectation.dig("source", "line").is_a?(Integer) && expectation.dig("source", "line").positive?
        case_issues << "expectation #{expectation.fetch('index')} has an invalid evaluation phase" unless expectation.dig("evaluation", "phase") == "post_state"
      end
      expectation_actions = actions.each_index.select { |index| actions[index].fetch("type").start_with?("expect_") }
      covered_actions = expectations.map { |expectation| expectation.fetch("action_index") }
      missing = expectation_actions - covered_actions
      case_issues << "IR expectation actions lack extraction records: #{missing.join(', ')}" unless missing.empty?
      {
        "name" => example.fetch("name"),
        "status" => case_issues.empty? ? "valid" : "invalid",
        "issues" => case_issues,
        "expectation_count" => expectations.length
      }
    end

    # AST -> IR -> Quint: every supported scenario must project to a Quint run
    # with its expectation checks.  `emit_quint` is deterministic and fails
    # closed for unsupported constructs.
    quint_cases = scenarios.map do |scenario|
      begin
        source = emit_quint({ "format" => "rails-quint-scenarios/v1", "scenarios" => [scenario] })
        expected_status = scenario.fetch("actions").select { |action| action.fetch("type") == "expect_status" }
                                  .map { |action| action.fetch("value") }
        expected_used = scenario.fetch("actions").select { |action| action.fetch("type") == "expect_used" }
                                .map { |action| action.fetch("value") }
        projected_status = source.scan(/statusHistory\.nth\(\d+\) == (-?\d+)/).flatten.map(&:to_i)
        projected_used = source.scan(/usedHistory\.nth\(\d+\) == (-?\d+)/).flatten.map(&:to_i)
        projection_matches = projected_status.sort == expected_status.sort &&
          projected_used.sort == expected_used.sort
        issues << "scenario #{scenario.fetch('name')} Quint checks differ from IR expectations" unless projection_matches
        {
          "scenario" => scenario.fetch("name"),
          "status" => projection_matches ? "compiled" : "mismatched_checks",
          "expectation_checks" => expected_status.length + expected_used.length,
          "projected_status_checks" => projected_status,
          "projected_used_checks" => projected_used,
          "quint_bytes" => source.bytesize
        }
      rescue Error => error
        issues << "scenario #{scenario.fetch('name')} does not project to Quint: #{error.message}"
        {
          "scenario" => scenario.fetch("name"),
          "status" => "rejected",
          "reason" => error.message
        }
      end
    end

    invalid_cases = cases.select { |item| item.fetch("status") == "invalid" }
    issues.concat(invalid_cases.flat_map { |item| item.fetch("issues").map { |issue| "#{item.fetch('name')}: #{issue}" } })
    {
      "status" => issues.empty? && invalid_cases.empty? ? "valid" : "invalid",
      "issues" => issues.uniq,
      "cases" => cases,
      "quint_cases" => quint_cases,
      "denominators" => {
        "examples" => examples.length,
        "scenarios" => scenarios.length,
        "expectations" => cases.sum { |item| item.fetch("expectation_count") },
        "valid_cases" => cases.count { |item| item.fetch("status") == "valid" },
        "invalid_cases" => invalid_cases.length
      }
    }
  end

  # Cross-check a (possibly hand-edited) scenario IR document against the
  # source AST.  This rejects stale or altered expected values that are
  # internally self-consistent but no longer faithful to the RSpec source.
  def self.validate_conversion(document, source_path:)
    source = extract(source_path)
    issues = []
    expected_scenarios = source.fetch("scenarios")
    actual_scenarios = document.fetch("scenarios")
    unless actual_scenarios.map { |scenario| scenario.fetch("name") } == expected_scenarios.map { |scenario| scenario.fetch("name") }
      issues << "scenario names differ from source"
    end
    cases = expected_scenarios.zip(actual_scenarios).map do |expected, actual|
      case_issues = []
      if actual.nil?
        case_issues << "missing scenario #{expected.fetch('name')}"
        next({ "name" => expected.fetch("name"), "status" => "invalid", "issues" => case_issues })
      end
      unless actual.fetch("total") == expected.fetch("total") &&
             actual.fetch("request_days") == expected.fetch("request_days")
        case_issues << "scenario constants differ from source"
      end
      expected_actions = expected.fetch("actions")
      actual_actions = actual.fetch("actions")
      if expected_actions.length != actual_actions.length
        case_issues << "action count differs from source"
      end
      expected_actions.zip(actual_actions).each_with_index do |(source_action, ir_action), index|
        if source_action != ir_action
          case_issues << "action #{index} differs from source AST"
        end
      end
      {
        "name" => expected.fetch("name"),
        "status" => case_issues.empty? ? "valid" : "invalid",
        "issues" => case_issues
      }
    end
    issues.concat(cases.select { |item| item.fetch("status") == "invalid" }
                       .flat_map { |item| item.fetch("issues").map { |issue| "#{item.fetch('name')}: #{issue}" } })
    {
      "status" => issues.empty? ? "valid" : "invalid",
      "issues" => issues.uniq,
      "cases" => cases,
      "denominators" => {
        "scenarios" => expected_scenarios.length,
        "actions" => expected_scenarios.sum { |scenario| scenario.fetch("actions").length }
      }
    }
  end

  def self.parse_internal(path, extraction: nil)
    begin
      source = File.read(path)
    rescue SystemCallError, IOError => error
      raise Error, "#{path}: unable to read RSpec source: #{error.message}"
    end
    result = Prism.parse(source, filepath: path)
    unless result.success?
      diagnostic = result.errors.first
      raise Error, "#{path}:#{diagnostic.location.start_line}:#{diagnostic.location.start_column}: #{diagnostic.message}"
    end

    scenarios = []
    root_body = result.value.statements.body
    root_body.each do |describe|
      # Rails specs may load their concrete execution helpers. That setup is
      # intentionally outside the abstract scenario translated to Quint.
      next if describe.is_a?(Prism::CallNode) && describe.name == :require_relative &&
        describe.receiver.nil? && describe.arguments&.arguments&.length == 1 &&
        describe.arguments.arguments.first.is_a?(Prism::StringNode) &&
        describe.arguments.arguments.first.unescaped == "rails_helper" && describe.block.nil?

      if describe.is_a?(Prism::CallNode) && %i[require require_relative].include?(describe.name)
        fail_at(describe, path, "RSpec helper imports other than require_relative 'rails_helper' are unsupported because loaded setup is not interpreted")
      end

      explicit_rspec_group = describe.is_a?(Prism::CallNode) && describe.name == :describe &&
        describe.receiver.is_a?(Prism::ConstantReadNode) && describe.receiver.name == :RSpec
      implicit_rspec_group = describe.is_a?(Prism::CallNode) && %i[describe context].include?(describe.name) &&
        describe.receiver.nil?
      unless (explicit_rspec_group || implicit_rspec_group) && describe.block
        fail_at(describe, path, "only literal top-level RSpec.describe/context groups are supported")
      end
      # The top-level title is validated but, as before, not part of scenario names.
      group_title_of(describe, path)
      collect_group_scenarios(describe, path, "", scenarios, extraction)
    end
    raise Error, "#{path}: no RSpec `it` examples found" if scenarios.empty?
    duplicate_name = scenarios.group_by { |scenario| scenario.fetch("name") }
                              .find { |_name, examples| examples.length > 1 }&.first
    if duplicate_name
      raise Error, "#{path}: duplicate RSpec example title `#{duplicate_name}` makes --scenario selection ambiguous"
    end

    [{ "format" => "rails-quint-scenarios/v1", "scenarios" => scenarios }, extraction]
  end

  def self.collect_group_scenarios(group, path, group_title, scenarios, extraction = nil)
    body = group.block.body
    statements = body.is_a?(Prism::StatementsNode) ? body.body : [body]
    statements.compact.each do |statement|
      if statement.is_a?(Prism::CallNode) && %i[describe context].include?(statement.name) &&
          statement.receiver.nil? && statement.block
        nested_title = [group_title, group_title_of(statement, path)].reject(&:empty?).join(" ")
        collect_group_scenarios(statement, path, nested_title, scenarios, extraction)
      elsif statement.is_a?(Prism::CallNode) && statement.name == :it && statement.receiver.nil?
        scenarios << parse_example(statement, path, group_title: group_title, extraction: extraction)
      else
        fail_at(statement, path,
                "RSpec groups support only nested literal describe/context and direct it examples; hooks, lets, and helper calls are unsupported")
      end
    end
  end

  # RSpec.describe accepts a class constant as well as a string, and
  # `type:` only selects rspec-rails helper modules, which this translator
  # never interprets. Any other metadata (skip:, pending:, focus:, if: ...)
  # decides whether an example runs, so ignoring it would translate a skipped
  # example as active; those are rejected instead.
  def self.group_title_of(group, path)
    title_node, *metadata = group.arguments&.arguments || []
    fail_at(group, path, "group title must be a string literal or a constant path") if title_node.nil?
    title =
      case title_node
      when Prism::StringNode then title_node.unescaped
      when Prism::ConstantReadNode, Prism::ConstantPathNode
        begin
          title_node.full_name
        rescue Prism::ConstantPathNode::DynamicPartsInConstantPathError
          fail_at(title_node, path, "group title must be a string literal or a constant path")
        end
      else fail_at(title_node, path, "group title must be a string literal or a constant path")
      end
    return title if metadata.empty?

    literal_type_only = metadata.length == 1 && metadata.first.is_a?(Prism::KeywordHashNode) &&
      metadata.first.elements.length == 1 && metadata.first.elements.first.is_a?(Prism::AssocNode) &&
      metadata.first.elements.first.key.is_a?(Prism::SymbolNode) &&
      metadata.first.elements.first.key.unescaped == "type" &&
      metadata.first.elements.first.value.is_a?(Prism::SymbolNode)
    fail_at(metadata.first, path, "group metadata other than a literal `type:` symbol is unsupported") unless literal_type_only
    title
  end

  def self.parse_example(node, path, group_title: nil, extraction: nil)
    fail_at(node, path, "RSpec it requires exactly one literal title") unless node.arguments&.arguments&.length == 1
    example_title = literal_string(node.arguments&.arguments&.first, path)
    name = [group_title, example_title].compact.reject(&:empty?).join(" ")
    block = node.block or fail_at(node, path, "RSpec example requires a block")
    fail_at(block, path, "RSpec example block parameters are unsupported") if block.parameters
    config = nil
    actions = []
    action_nodes = []
    expectations = []
    push_action = lambda do |action, source_node|
      actions << action
      action_nodes << source_node
    end
    statements = block.body.is_a?(Prism::StatementsNode) ? block.body.body : [block.body]
    statements.compact.each do |statement|
      fail_at(statement, path, "example statements must be supported DSL or RSpec eq expectations") unless statement.is_a?(Prism::CallNode)

      case statement.name
      when :initial
        fail_at(statement, path, "initial must be a direct DSL call") unless statement.receiver.nil?
        fail_at(statement, path, "initial accepts exactly one keyword argument set and no block") unless
          statement.arguments&.arguments&.length == 1 && statement.block.nil?
        fail_at(statement, path, "initial state must be declared once before actions") if config || !actions.empty?
        options = statement.arguments&.arguments&.first
        fail_at(statement, path, "initial requires literal total: and request_days:") unless options.is_a?(Prism::KeywordHashNode)
        pairs = literal_keyword_pairs(options, path, "initial")
        config = {}
        field_names = pairs.map { |pair| pair.key.unescaped.to_sym }
        duplicate = field_names.tally.find { |_field, count| count > 1 }&.first
        fail_at(options, path, "duplicate initial field `#{duplicate}`") if duplicate
        pairs.each do |pair|
          key = pair.key.unescaped.to_sym
          fail_at(pair, path, "unsupported initial field `#{key}`") unless %i[total request_days].include?(key)
          config[key] = integer_literal(pair.value, path)
        end
        unless config.keys.sort == %i[request_days total] && config[:total].positive? && config[:request_days].positive?
          fail_at(options, path, "initial requires positive total and request_days")
        end
      when :approve, :create_request
        fail_at(statement, path, "#{statement.name} must be a direct DSL call") unless statement.receiver.nil?
        args = statement.arguments&.arguments || []
        if statement.name == :create_request
          fail_at(statement, path, "create_request accepts exactly one keyword argument set and no block") unless args.length == 1 && statement.block.nil?
          options = args.last
          fail_at(statement, path, "create_request requires literal request_id:, employee_id:, actor_id:, and idempotency_key:") unless options.is_a?(Prism::KeywordHashNode)
          pairs = literal_keyword_pairs(options, path, "create_request")
          field_names = pairs.map { |pair| pair.key.unescaped.to_sym }
          duplicate = field_names.tally.find { |_field, count| count > 1 }&.first
          fail_at(options, path, "duplicate create_request field `#{duplicate}`") if duplicate
          fields = pairs.to_h { |pair| [pair.key.unescaped.to_sym, pair.value] }
          fail_at(statement, path, "unsupported create_request fields") unless fields.keys.sort == %i[actor_id employee_id idempotency_key request_id]
          key = fields.fetch(:idempotency_key)
          fail_at(key, path, "idempotency_key must be a string literal") unless key.is_a?(Prism::StringNode)
          fail_at(key, path, "idempotency_key must match [A-Za-z0-9_-]{1,64}") unless key.unescaped.match?(/\A[A-Za-z0-9_-]{1,64}\z/)
          push_action.call({ "type" => "create_request", "request_id" => integer_literal(fields.fetch(:request_id), path),
                             "employee_id" => integer_literal(fields.fetch(:employee_id), path),
                             "actor_id" => integer_literal(fields.fetch(:actor_id), path), "idempotency_key" => key.unescaped }, statement)
        else
          fail_at(statement, path, "approve blocks are unsupported") if statement.block
          if args.length == 2
            push_action.call({ "type" => "approve", "actor_id" => integer_literal(args[0], path),
                               "request_id" => integer_literal(args[1], path) }, statement)
          elsif args.length == 1 && args.first.is_a?(Prism::KeywordHashNode)
            pairs = literal_keyword_pairs(args.first, path, "approve")
            field_names = pairs.map { |pair| pair.key.unescaped.to_sym }
            duplicate = field_names.tally.find { |_field, count| count > 1 }&.first
            fail_at(args.first, path, "duplicate approve field `#{duplicate}`") if duplicate
            fields = pairs.to_h { |pair| [pair.key.unescaped.to_sym, pair.value] }
            fail_at(statement, path, "approve requires actor_id: and request_id:") unless fields.keys.sort == %i[actor_id request_id]
            push_action.call({ "type" => "approve", "actor_id" => integer_literal(fields.fetch(:actor_id), path),
                               "request_id" => integer_literal(fields.fetch(:request_id), path) }, statement)
          else
            fail_at(statement, path, "approve requires actor_id and request_id")
          end
        end
      when :to
        fail_at(statement, path, "RSpec expectations must be direct expression statements") unless statement.receiver.is_a?(Prism::CallNode)
        fail_at(statement, path, "RSpec to accepts exactly one matcher and no block") unless
          statement.arguments&.arguments&.length == 1 && statement.block.nil?
        unless actions.any? { |action| %w[approve create_request].include?(action.fetch("type")) }
          fail_at(statement, path, "expectations must follow a supported operation")
        end
        value, expectation = parse_expectation(statement, path)
        push_action.call(value, statement)
        expectation["action_index"] = actions.length - 1
        expectation["index"] = expectations.length
        expectation["evaluation_order"] = actions.length - 1
        expectations << expectation
      else
        fail_at(statement, path, "unsupported example statement `#{statement.name}`")
      end
    end
    fail_at(node, path, "example must declare its initial state") unless config
    raise Error, "#{path}:#{node.location.start_line}: example has no operations or expectations" if actions.empty?
    unless actions.any? { |action| %w[approve create_request].include?(action.fetch("type")) }
      fail_at(node, path, "example must contain at least one supported operation")
    end

    created_request_ids = actions.filter_map do |action|
      action.fetch("request_id") if action.fetch("type") == "create_request"
    end
    fixture_request_ids = actions.filter_map do |action|
      action.fetch("request_id") if action.fetch("type") == "approve"
    end.uniq - created_request_ids
    collision = actions.find do |action|
      action.fetch("type") == "create_request" &&
        fixture_request_ids.any? do |request_id|
          action.fetch("idempotency_key") == "fixture-#{request_id}"
        end
    end
    if collision
      fixture_id = fixture_request_ids.find do |request_id|
        collision.fetch("idempotency_key") == "fixture-#{request_id}"
      end
      fail_at(node, path,
              "idempotency_key `#{collision.fetch('idempotency_key')}` collides with implicit request fixture #{fixture_id}")
    end

    if extraction
      extraction << {
        "name" => name,
        "source" => node_span(node),
        "actions" => actions.each_with_index.map do |action, index|
          {
            "index" => index,
            "type" => action.fetch("type"),
            "source" => node_span(action_nodes.fetch(index))
          }
        end,
        "expectations" => expectations
      }
    end
    { "name" => name, "total" => config.fetch(:total), "request_days" => config.fetch(:request_days), "actions" => actions }
  end

  def self.parse_expectation(node, path)
    expect_call = node.receiver
    matcher = node.arguments&.arguments&.first
    unless expect_call.is_a?(Prism::CallNode) && expect_call.name == :expect && expect_call.receiver.nil? &&
        expect_call.arguments&.arguments&.length == 1 && expect_call.block.nil? &&
        matcher.is_a?(Prism::CallNode) && matcher.name == :eq && matcher.receiver.nil? &&
        matcher.arguments&.arguments&.length == 1 && matcher.block.nil?
      fail_at(node, path, "only expect(status|used).to eq(literal) is supported")
    end
    field_call = expect_call.arguments&.arguments&.first
    unless field_call.is_a?(Prism::CallNode) && field_call.receiver.nil? && field_call.name &&
        field_call.arguments.nil? && field_call.block.nil? && %i[status used].include?(field_call.name)
      fail_at(expect_call, path, "expect only supports status and used")
    end
    expected = matcher.arguments&.arguments&.first
    value = if expected.is_a?(Prism::SymbolNode)
              expected.unescaped
            elsif expected.is_a?(Prism::StringNode)
              expected.unescaped
            else
              integer_literal(expected, path)
            end
    action = case field_call.name
             when :status
               normalized = { "ok" => 200, "created" => 201, "unprocessable_entity" => 422, "forbidden" => 403 }.fetch(value, value)
               fail_at(matcher, path, "status must be 200, 201, 403, or 422") unless [200, 201, 403, 422].include?(normalized)
               { "type" => "expect_status", "value" => normalized }
             when :used then { "type" => "expect_used", "value" => integer_literal(expected, path) }
             end
    expected_record = {
      "kind" => expected.is_a?(Prism::SymbolNode) ? "symbol" : (expected.is_a?(Prism::StringNode) ? "string" : "integer"),
      "source" => expected.slice,
      "value" => action.fetch("value"),
      "source_span" => node_span(expected)
    }
    if field_call.name == :status && action.fetch("value") != value
      expected_record["source_value"] = value
      expected_record["normalization"] = "rails_http_status_symbol"
    end
    extraction = {
      "action_type" => action.fetch("type"),
      "matcher" => "eq",
      "positive" => true,
      "actual" => {
        "kind" => "field",
        "name" => field_call.name.to_s,
        "source" => field_call.slice,
        "source_span" => node_span(field_call)
      },
      "expected" => expected_record,
      "source" => node_span(node),
      "phase" => "post_state",
      "evaluation" => {
        "phase" => "post_state",
        "pre_state" => false,
        "in_flight" => false,
        "post_state" => true,
        "raises" => false
      },
      "expected_provenance" => "source_ast",
      "actual_provenance" => "source_ast",
      "preserved_on_failure" => true
    }
    [action, extraction]
  end

  def self.node_span(node)
    { "line" => node.location.start_line, "column" => node.location.start_column }
  end

  def self.literal_string(node, path)
    return node.unescaped if node.is_a?(Prism::StringNode)

    fail_at(node, path, "scenario name must be a string literal")
  end

  def self.integer_literal(node, path)
    if node.is_a?(Prism::IntegerNode) && node.value >= 0 && node.value <= MAX_NAT
      return node.value
    end

    fail_at(node, path, "expected an integer literal between 0 and #{MAX_NAT}")
  end

  def self.literal_keyword_pairs(node, path, context)
    pairs = node.elements
    unless pairs.all? do |pair|
        pair.is_a?(Prism::AssocNode) && pair.key.is_a?(Prism::SymbolNode)
      end
      fail_at(node, path,
              "#{context} only accepts literal keyword fields; splats and computed keys are unsupported")
    end
    pairs
  end

  def self.fail_at(node, path, message)
    raise Error, "#{path}:#{node.location.start_line}:#{node.location.start_column}: #{message}"
  end

  def self.emit_proof_quint(document)
    full_model = emit_quint(document)
    scenario = document.fetch("scenarios").fetch(0)
    history_vars = %w[
      trace actorTrace dayTrace statusHistory usedHistory actorHistory requestHistory
      operationHistory operationRequestHistory operationActorHistory operationDayHistory
    ]
    observation_vars = history_vars + %w[effectTrace]
    action_blocks = lambda do |source|
      source_lines = source.lines
      starts = source_lines.each_index.select do |index|
        source_lines[index].match?(/^  action [A-Za-z][A-Za-z0-9_]*/)
      end
      starts.map do |start|
        finish = ((start + 1)...source_lines.length).find do |index|
          source_lines[index].match?(/^  (?:action|invariant|run)\b/)
        end || source_lines.length
        block = source_lines[start...finish].join
        name = source_lines[start].match(/^  action ([A-Za-z][A-Za-z0-9_]*)/).captures.first
        [name, block]
      end.to_h
    end
    source_action_blocks = action_blocks.call(full_model)
    source_action_counts = source_action_blocks.to_h do |action_name, block|
      counts = history_vars.to_h do |name|
        [name, block.scan(/\b#{Regexp.escape(name)}' = #{Regexp.escape(name)}\.append\(/).length]
      end
      [action_name, counts]
    end

    lines = full_model.lines.map do |line|
      history_declaration = /^\s*var (#{history_vars.join('|')}): .+$/
      if (match = history_declaration.match(line))
        "  var #{match[1]}Count: int\n"
      elsif line.match?(/^\s*var effectTrace:/) || line.match?(/^\s*run extractedScenario/)
        ""
      elsif line.match?(/^\s*invariant observation_histories_aligned\b/)
        history_vars.reduce(line) do |result, name|
          result.gsub("#{name}.length()", "#{name}Count")
        end
      else
        result = line.dup
        history_vars.each do |name|
          result.gsub!(/\b#{Regexp.escape(name)}' = #{Regexp.escape(name)}\.append\([^)]*\)/,
                       "#{name}Count' = #{name}Count + 1")
          result.gsub!(/\b#{Regexp.escape(name)}' = List\(\)/,
                       "#{name}Count' = 0")
          result.gsub!(/\b#{Regexp.escape(name)}' = #{Regexp.escape(name)}\b(?!\.)/,
                       "#{name}Count' = #{name}Count")
        end
        result.gsub!(/, effectTrace' = .*?(?=, [A-Za-z][A-Za-z0-9]*' =| \}|$)/, "")
        result
      end
    end
    projected_action_counts = action_blocks.call(lines.join).to_h do |action_name, block|
      counts = history_vars.to_h do |name|
        [name, block.scan(/\b#{Regexp.escape(name)}Count' = #{Regexp.escape(name)}Count \+ 1/).length]
      end
      [action_name, counts]
    end
    unless source_action_counts == projected_action_counts &&
        source_action_counts.values.any? { |counts| counts.values.any?(&:positive?) }
      raise Error, "proof projection did not preserve observation-history appends per action"
    end
    projected = lines.join
    total_literal = "  pure val total = #{scenario.fetch('total')}"
    days_literal = "  pure val requestDays = #{scenario.fetch('request_days')}"
    raise Error, "proof projection could not generalize total" unless projected.include?(total_literal)
    raise Error, "proof projection could not generalize requestDays" unless projected.include?(days_literal)
    raise Error, "proof projection lost history alignment invariant" unless projected.include?("invariant observation_histories_aligned")
    projected = projected.sub(total_literal, "  const total: int\n  assume nonnegative_total = total >= 0")
    projected = projected.sub(days_literal, "  const requestDays: int\n  assume positive_request = requestDays > 0")
    leftovers = observation_vars.select do |name|
      projected.match?(/\b#{Regexp.escape(name)}(?:'|\.|\s*:)/)
    end
    leftover_lines = projected.lines.select do |line|
      leftovers.any? { |name| line.match?(/\b#{Regexp.escape(name)}(?:'|\.|\s*:)/) }
    end
    raise Error, "proof projection left observation state: #{leftovers.join(', ')}\n#{leftover_lines.join}" unless leftovers.empty?
    raise Error, "proof projection still contains an unbounded List" if projected.match?(/\bList\b/)

    projected
  end

  def self.emit_quint(document)
    scenarios = document.fetch("scenarios")
    raise Error, "select one scenario per Quint module; pass --scenario NAME" if scenarios.length > 1
    scenario = scenarios.fetch(0)
    lines = [
      "module leave_approval {",
      "  type Employee = owner | manager | peer",
      "  type Request = first | second",
      "  pure val Employees = Set(owner, manager, peer)",
      "  pure val Requests = Set(first, second)", "",
      "  pure val total = #{scenario.fetch('total')}", "  pure val requestDays = #{scenario.fetch('request_days')}", "",
      "  var used: int", "  var lastStatus: int", "  var approved: Set[Request]", "  var approverFirst: Employee", "  var approverSecond: Employee", "  var trace: List[Request]", "  var actorTrace: List[Employee]", "  var dayTrace: List[int]", "  var statusHistory: List[int]", "  var usedHistory: List[int]", "  var actorHistory: List[Employee]", "  var requestHistory: List[Request]", "",
      "  var transactionDepth: int", "  var requestRows: Set[Request]", "  var requestKeyFirst: str", "  var requestKeySecond: str", "  var effectTrace: List[str]", "  var operationHistory: List[str]", "  var operationRequestHistory: List[Request]", "  var operationActorHistory: List[Employee]", "  var operationDayHistory: List[int]", "",
      "  action init = all { used' = 0, lastStatus' = 200, approved' = Set(), approverFirst' = owner, approverSecond' = owner, trace' = List(), actorTrace' = List(), dayTrace' = List(), statusHistory' = List(), usedHistory' = List(), actorHistory' = List(), requestHistory' = List(), transactionDepth' = 0, requestRows' = Set(), requestKeyFirst' = \"\", requestKeySecond' = \"\", effectTrace' = List(), operationHistory' = List(), operationRequestHistory' = List(), operationActorHistory' = List(), operationDayHistory' = List() }", "",
      "  action approve(actor: Employee, request: Request): bool = all {",
      "    actor != owner, actor == manager, request.in(requestRows),",
      "    if (request.in(approved)) {",
      "      all { used' = used, lastStatus' = 200, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"request_read\").append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"approve\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }",
      "    } else {",
      "      all { not(request.in(approved)), used + requestDays <= total, used' = used + requestDays, lastStatus' = 200, approved' = approved.union(Set(request)), approverFirst' = if (request == first) { actor } else { approverFirst }, approverSecond' = if (request == second) { actor } else { approverSecond }, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used + requestDays), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"request_read\").append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"employee_update\").append(\"request_update\").append(\"audit_insert\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"approve\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }",
      "    },",
      "  }", "",
      "  action reject(actor: Employee, request: Request): bool = all {",
      "    actor != owner, actor == manager, request.in(requestRows), not(request.in(approved)), used + requestDays > total,",
      "    used' = used, lastStatus' = 422, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(422), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"request_read\").append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"audit_insert\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"approve\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)",
      "  }", "",
      "  action retryApprove(actor: Employee, request: Request): bool = all {",
      "    actor != owner, actor == manager, request.in(requestRows), request.in(approved),",
      "    used' = used, lastStatus' = 200, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"request_read\").append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"approve\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)",
      "  }", "",
      "  action denyApproval(actor: Employee, request: Request): bool = all {",
      "    actor == peer, request.in(requestRows), used' = used, lastStatus' = 403, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace.append(request), actorTrace' = actorTrace.append(actor), dayTrace' = dayTrace.append(requestDays), statusHistory' = statusHistory.append(403), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory.append(actor), requestHistory' = requestHistory.append(request), requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"request_read\").append(\"employee_read\"), operationHistory' = operationHistory.append(\"approve\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)",
      "  }", "",
      "  action createRequest(request: Request, actor: Employee, key: str): bool = all {",
      "    actor == owner,",
      "    if (request.in(requestRows)) {",
      "      all { if (request == first) { requestKeyFirst == key } else { requestKeySecond == key }, used' = used, lastStatus' = 200, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(200), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"create_request\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }",
      "    } else {",
      "      all { request.in(approved) == false, used + requestDays <= total, used' = used, lastStatus' = 201, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(201), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, transactionDepth' = transactionDepth, requestRows' = requestRows.union(Set(request)), requestKeyFirst' = if (request == first) { key } else { requestKeyFirst }, requestKeySecond' = if (request == second) { key } else { requestKeySecond }, effectTrace' = effectTrace.append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"request_insert\").append(\"audit_insert\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"create_request\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays) }",
      "    }",
      "  }", "",
      "  action seedRequest(request: Request, actor: Employee, key: str): bool = all {",
      "    actor == owner, not(request.in(requestRows)), request.in(approved) == false,",
      "    used' = used, lastStatus' = 201, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(201), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, requestRows' = requestRows.union(Set(request)), requestKeyFirst' = if (request == first) { key } else { requestKeyFirst }, requestKeySecond' = if (request == second) { key } else { requestKeySecond }, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"request_insert\").append(\"audit_insert\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"create_request\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)",
      "  }", "",
      "  action rejectCreate(request: Request, actor: Employee): bool = all {",
      "    actor == owner, not(request.in(requestRows)), used + requestDays > total,",
      "    used' = used, lastStatus' = 422, approved' = approved, approverFirst' = approverFirst, approverSecond' = approverSecond, trace' = trace, actorTrace' = actorTrace, dayTrace' = dayTrace, statusHistory' = statusHistory.append(422), usedHistory' = usedHistory.append(used), actorHistory' = actorHistory, requestHistory' = requestHistory, requestRows' = requestRows, requestKeyFirst' = requestKeyFirst, requestKeySecond' = requestKeySecond, transactionDepth' = transactionDepth, effectTrace' = effectTrace.append(\"employee_read\").append(\"transaction_begin\").append(\"employee_read\").append(\"request_read\").append(\"transaction_commit\"), operationHistory' = operationHistory.append(\"create_request\"), operationRequestHistory' = operationRequestHistory.append(request), operationActorHistory' = operationActorHistory.append(actor), operationDayHistory' = operationDayHistory.append(requestDays)",
      "  }", "",
      "  action extractedCreateRequest(request: Request, actor: Employee, key: str): bool = if (request.in(requestRows)) { createRequest(request, actor, key) } else { if (used + requestDays <= total) { createRequest(request, actor, key) } else { rejectCreate(request, actor) } }", "",
      "  action step = any {",
      "    approve(manager, first), reject(manager, first), retryApprove(manager, first), denyApproval(peer, first),",
      "    approve(manager, second), reject(manager, second), retryApprove(manager, second), denyApproval(peer, second),",
      "    extractedCreateRequest(first, owner, \"model-key-first\"), extractedCreateRequest(second, owner, \"model-key-second\")",
      "  }",
      "  invariant no_self_approval = (not(first.in(approved)) or approverFirst != owner) and (not(second.in(approved)) or approverSecond != owner)",
      "  invariant within_balance = used <= total",
      "  invariant approvals_match_usage = used == approved.size() * requestDays",
      "  invariant transactions_closed = transactionDepth == 0",
      "  invariant approved_has_request_row = approved.subseteq(requestRows)",
      "  invariant observation_histories_aligned = statusHistory.length() == usedHistory.length() and statusHistory.length() == operationHistory.length() and operationHistory.length() == operationRequestHistory.length() and operationHistory.length() == operationActorHistory.length() and operationHistory.length() == operationDayHistory.length() and trace.length() == actorTrace.length() and trace.length() == dayTrace.length() and trace.length() == actorHistory.length() and trace.length() == requestHistory.length() and trace.length() <= operationHistory.length()",
      "  action extractedApprove(actor: Employee, request: Request): bool = if (actor == peer) { denyApproval(actor, request) } else { if (request.in(approved)) { retryApprove(actor, request) } else { if (used + requestDays <= total) { approve(actor, request) } else { reject(actor, request) } } }"
    ]
    scenarios.each_with_index do |scenario, index|
      checks = scenario.fetch("actions").select { |action| action["type"].start_with?("expect_") }
      raise Error, "#{scenario.fetch('name')}: scenario must include observable assertions" if checks.empty?
      if checks.any? { |check| check["type"] == "expect_status" && ![200, 201, 403, 422].include?(check["value"]) }
        raise Error, "#{scenario.fetch('name')}: status must be 200, 201, 403, or 422 in this model" unless [200, 201, 403, 422].include?(check["value"])
      end
      requests = scenario.fetch("actions").select { |action| action["type"] == "approve" }.map { |action| action.fetch("request_id") }.uniq
      unsupported = requests.find { |request_id| ![1, 2].include?(request_id) }
      raise Error, "#{scenario.fetch('name')}: request ID #{unsupported} is outside the finite model" if unsupported
      bad_actor = scenario.fetch("actions").find do |action|
        action["type"] == "approve" && ![10, 11].include?(action.fetch("actor_id"))
      end
      raise Error, "#{scenario.fetch('name')}: only modeled manager ID 10 or unauthorized peer ID 11 may approve" if bad_actor
      unknown_requests = scenario.fetch("actions").select { |action| action["type"] == "approve" }.map { |action| action.fetch("request_id") }.reject { |id| [1, 2].include?(id) }
      raise Error, "#{scenario.fetch('name')}: request IDs outside the finite model" unless unknown_requests.empty?
      created_request_ids = scenario.fetch("actions").select { |action| action["type"] == "create_request" }.map { |action| action.fetch("request_id") }
      unsupported_create_id = created_request_ids.find { |request_id| ![1, 2].include?(request_id) }
      raise Error, "#{scenario.fetch('name')}: create request ID #{unsupported_create_id} is outside the finite model" if unsupported_create_id
      created_by_key = {}
      created_by_id = {}
      scenario.fetch("actions").select { |action| action["type"] == "create_request" }.each do |action|
        request_id = action.fetch("request_id")
        key = action.fetch("idempotency_key")
        if created_by_key.key?(key) && created_by_key.fetch(key) != request_id
          raise Error, "#{scenario.fetch('name')}: one idempotency key cannot name two modeled requests"
        end
        if created_by_id.key?(request_id) && created_by_id.fetch(request_id) != key
          raise Error, "#{scenario.fetch('name')}: one modeled request cannot be created with different idempotency keys"
        end
        created_by_key[key] = request_id
        created_by_id[request_id] = key
      end
      safe_name = "extractedScenario#{index + 1}Test"
      lines << "  // Source scenario: #{scenario.fetch('name').gsub(/[^[:alnum:] _-]/, '')}"
      run = "init"
      action_index = 0
      expected_effects = []
      modeled_used = 0
      modeled_approved = {}
      modeled_created_keys = {}
      modeled_rejected_creates = {}
      request_ids = scenario.fetch("actions").select { |action| action.fetch("type") == "approve" }.map { |action| action.fetch("request_id") }.uniq
      created_request_ids = scenario.fetch("actions").select { |action| action.fetch("type") == "create_request" }.map { |action| action.fetch("request_id") }
      seen_created_request_ids = []
      (request_ids - created_request_ids).each do |request_id|
        request = request_id == 1 ? "first" : "second"
        run = "(#{run}).then(seedRequest(#{request}, owner, \"fixture-#{request_id}\"))"
        expected_effects.concat(RailsEffectContract.trace("create_insert_with_key"))
        action_index += 1
      end
      history_checks = []
      scenario.fetch("actions").each do |item|
        case item.fetch("type")
        when "create_request"
          key = item.fetch("idempotency_key").inspect
          request_id = item.fetch("request_id")
          raise Error, "#{scenario.fetch('name')}: request ID #{request_id} is outside the finite model" unless [1, 2].include?(request_id)
          raise Error, "#{scenario.fetch('name')}: create_request only models owner 1 requesting for themself" unless item.fetch("employee_id") == 1 && item.fetch("actor_id") == 1
          request = request_id == 1 ? "first" : "second"
          run = "(#{run}).then(extractedCreateRequest(#{request}, #{item.fetch('actor_id') == 1 ? 'owner' : 'manager'}, #{key}))"
          key_value = item.fetch("idempotency_key")
          if modeled_created_keys.key?(key_value)
            expected_effects.concat(RailsEffectContract.trace("create_retry_with_key"))
          elsif modeled_used + scenario.fetch("request_days") > scenario.fetch("total")
            expected_effects.concat(RailsEffectContract.trace("create_reject_with_key"))
            modeled_rejected_creates[request_id] = true
          else
            expected_effects.concat(RailsEffectContract.trace("create_insert_with_key"))
            modeled_created_keys[key_value] = request_id
          end
          seen_created_request_ids << request_id
          action_index += 1
        when "approve"
          if created_request_ids.include?(item.fetch("request_id")) &&
              !seen_created_request_ids.include?(item.fetch("request_id"))
            raise Error, "#{scenario.fetch('name')}: cannot approve request #{item.fetch('request_id')} before its create operation"
          end
          if modeled_rejected_creates[item.fetch("request_id")]
            raise Error, "#{scenario.fetch('name')}: cannot approve request #{item.fetch('request_id')} after its create was rejected"
          end
          actor = item.fetch("actor_id") == 10 ? "manager" : "peer"
          request = item.fetch("request_id") == 1 ? "first" : "second"
          action_call = "extractedApprove(#{actor}, #{request})"
          run = "(#{run}).then(#{action_call})"
          request_id = item.fetch("request_id")
          if item.fetch("actor_id") != 10
            expected_effects.concat(RailsEffectContract.trace("approve_unauthorized"))
          elsif modeled_approved[request_id]
            expected_effects.concat(RailsEffectContract.trace("approve_retry"))
          elsif modeled_used + scenario.fetch("request_days") <= scenario.fetch("total")
            expected_effects.concat(RailsEffectContract.trace("approve_insert"))
            modeled_used += scenario.fetch("request_days")
            modeled_approved[request_id] = true
          else
            expected_effects.concat(RailsEffectContract.trace("approve_reject"))
          end
          action_index += 1
        when "expect_status"
          history_checks << "statusHistory.nth(#{action_index - 1}) == #{item.fetch('value')}"
        when "expect_used"
          history_checks << "usedHistory.nth(#{action_index - 1}) == #{item.fetch('value')}"
        end
      end
      history_checks << "statusHistory.length() == #{action_index}"
      history_checks << "effectTrace == List(#{expected_effects.map(&:inspect).join(', ')})"
      run = "(#{run}).expect(#{history_checks.join(' and ')})"
      lines << "  run #{safe_name} = #{run}"
      lines << ""
    end
    lines << "}"
    lines.join("\n")
  end
end

if $PROGRAM_NAME == __FILE__
  options = { format: "quint" }
  OptionParser.new do |parser|
    parser.banner = "Usage: ruby tools/rspec_to_quint.rb [--format quint|proof-quint|json|extraction] [--scenario NAME] FILE"
    parser.on("--format FORMAT", %w[quint proof-quint json extraction]) { |value| options[:format] = value }
    parser.on("--scenario NAME") { |value| options[:scenario] = value }
  end.parse!

  abort "expected one RSpec file" unless ARGV.length == 1
  begin
    if options[:format] == "extraction"
      output = JSON.pretty_generate(RSpecToQuint.extract(ARGV.fetch(0)))
    else
      result = RSpecToQuint.parse(ARGV.fetch(0))
      if options[:format] != "json"
        selected = options[:scenario] && result.fetch("scenarios").select { |scenario| scenario.fetch("name") == options[:scenario] }
        if selected
          raise RSpecToQuint::Error, "unknown scenario `#{options[:scenario]}`" if selected.empty?
          result = result.merge("scenarios" => selected)
        elsif result.fetch("scenarios").length > 1
          raise RSpecToQuint::Error, "--scenario is required when the input contains multiple scenarios"
        end
      end
      if options[:format] == "json"
        output = JSON.pretty_generate(result)
      elsif options[:format] == "proof-quint"
        output = RSpecToQuint.emit_proof_quint(result)
      else
        output = RSpecToQuint.emit_quint(result)
      end
    end
    puts output
  rescue RSpecToQuint::Error => error
    warn error.message
    exit 1
  end
end
