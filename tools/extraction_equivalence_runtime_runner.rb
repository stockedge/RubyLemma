#!/usr/bin/env ruby
# frozen_string_literal: true

# W-RF03.3 / Issue #200 real CRuby runtime runner.
# Executed as an isolated subprocess by RailsFormal::ExtractionEquivalence.
# It loads the generated extracted module and the hand-authored independent
# oracle, evaluates actual fixture guard expressions/methods in CRuby over the
# declared finite domains (plus seeded PBT samples), checks negative intended
# mutations and outside-domain behavior, and replays Quint ITF traces.

require "digest"
require "json"
require "optparse"
require "prism"

module RF03RuntimeRunner
  module_function

  def normalize(text)
    text.to_s.gsub(/\r\n/, "\n")
  end

  def sha256_file(path)
    Digest::SHA256.hexdigest(normalize(File.binread(path)))
  end

  def slice_location(source, loc)
    lines = source.lines
    start_offset = lines[0...(loc.fetch("line") - 1)].sum(&:length) + loc.fetch("column")
    end_offset = lines[0...(loc.fetch("end_line") - 1)].sum(&:length) + loc.fetch("end_column")
    source[start_offset...end_offset]
  end

  def expression_shape(source_expression)
    parsed = Prism.parse("(#{source_expression})")
    raise "failed to parse source expression #{source_expression.inspect}" unless parsed.success?

    receivers = {}
    direct = []
    variable_name = lambda do |node|
      return node.name.to_s if node.is_a?(Prism::LocalVariableReadNode)
      if node.is_a?(Prism::CallNode) && node.receiver.nil? &&
         (node.arguments.nil? || node.arguments.arguments.empty?) && node.block.nil? &&
         node.name.to_s.match?(/\A[a-z_][A-Za-z0-9_]*\z/)
        return node.name.to_s
      end
      nil
    end
    walk = lambda do |node, as_receiver|
      return unless node

      if (variable = variable_name.call(node))
        direct << variable unless as_receiver
        return
      end
      case node
      when Prism::CallNode
        receiver = node.receiver
        args = node.arguments ? node.arguments.arguments : []
        receiver_variable = receiver ? variable_name.call(receiver) : nil
        if receiver_variable && args.empty? && node.block.nil? && node.name.to_s != "!" &&
           node.name.to_s.match?(/\A[a-z_][A-Za-z0-9_]*[?!]?\z/)
          receivers[receiver_variable] ||= []
          receivers[receiver_variable] |= [node.name.to_s]
          walk.call(receiver, true)
          return
        end
        walk.call(receiver, as_receiver) if receiver
        args.each { |arg| walk.call(arg, false) }
      else
        node.compact_child_nodes.each { |child| walk.call(child, as_receiver) }
      end
    end
    walk.call(parsed.value, false)
    { receivers: receivers.transform_values(&:uniq), direct: direct.uniq }
  end

  def parameter_bindings(parameters, shape)
    flat = parameters.map { |param| param.fetch("name") }
    receiver_variables = {}
    direct_variables = []
    flat.each do |name|
      matched = shape[:receivers].find do |receiver, fields|
        fields.any? { |field| "#{receiver}_#{field}" == name }
      end
      if matched
        receiver_name, fields = matched
        field = fields.find { |candidate_field| "#{receiver_name}_#{candidate_field}" == name }
        receiver_variables[receiver_name] ||= []
        receiver_variables[receiver_name] << field
      elsif shape[:direct].include?(name)
        direct_variables << name
      else
        direct_variables << name
      end
    end
    { flat: flat, receivers: receiver_variables, direct: direct_variables }
  end

  def define_expression_method(expression_text, parameters, shape)
    bindings = parameter_bindings(parameters, shape)
    lines = ["module RF03Generated", "  class << self"]
    lines << "    def call_original(#{bindings[:flat].join(', ')})"
    bindings[:receivers].each do |receiver, fields|
      args = fields.map { |field| "#{receiver}_#{field}" }.join(", ")
      symbols = fields.map { |field| ":#{field}" }.join(", ")
      lines << "      #{receiver} = Struct.new(#{symbols}).new(#{args})"
    end
    lines << "      (#{expression_text})"
    lines << "    end"
    lines << "  end"
    lines << "end"
    # Evaluate in a named reusable module to avoid warnings about dynamic constants.
    code = lines.join("\n")
    Object.send(:remove_const, :RF03Generated) if Object.const_defined?(:RF03Generated)
    Object.class_eval(code, "(rf03_original_expression)", 1)
    Object.const_get(:RF03Generated).method(:call_original)
  rescue SyntaxError, StandardError => error
    raise "failed to compile original expression #{expression_text.inspect}: #{error.class}: #{error.message}"
  end

  def load_original_methods(root, config, candidates)
    # Provide the minimal neutral base class surface required to load the
    # fixture model/policy/service files in a real CRuby subprocess.
    unless Object.const_defined?(:ApplicationRecord)
      Object.const_set(:ApplicationRecord, Class.new do
        def self.before_update(*); end
        def self.after_update(*); end
        def self.before_save(*); end
        def self.after_save(*); end
        def self.belongs_to(*); end
        def self.has_many(*); end
        def self.table_name=(*); end
      end)
    end
    paths = candidates.flat_map do |candidate|
      candidate.fetch("sites").select { |site| %w[model policy service callback].include?(site["category"]) }
               .map { |site| site.dig("source", "path") }
    end.uniq
    loaded = []
    paths.each do |relative|
      path = File.join(root, relative)
      next unless File.file?(path)
      next if loaded.include?(relative)

      load path
      loaded << relative
    end
    # Attach simple attribute accessors for model replay without changing
    # target files on disk.
    if Object.const_defined?(:LeaveRequest)
      attribute_names = candidates.flat_map { |candidate| candidate.fetch("parameters").map { |p| p["name"] } }.uniq
      klass = Object.const_get(:LeaveRequest)
      klass.class_eval do
        attribute_names.each { |name| attr_accessor name.to_sym unless method_defined?(:"#{name}=") }
        attr_accessor :status unless method_defined?(:status=)
        unless method_defined?(:audit_approval!)
          define_method(:audit_approval!) { true }
        end
      end
    end
    loaded
  end

  def method_arguments(method_obj, row, candidate_params)
    names = method_obj.parameters.map(&:last).compact.map(&:to_s)
    names.map do |name|
      if row.key?(name)
        row.fetch(name)
      else
        prefix = "#{name}_"
        fields = candidate_params.filter_map do |param|
          param_name = param.fetch("name")
          next unless param_name.start_with?(prefix)

          [param_name.delete_prefix(prefix), row.fetch(param_name)]
        end
        raise "cannot bind method argument #{name.inspect} from row #{row.inspect}" if fields.empty?

        Struct.new(*fields.map { |field, _| field.to_sym }).new(*fields.map(&:last))
      end
    end
  end

  def evaluate_actual_method(site, row, candidate_params)
    class_name = site.fetch("enclosing_class")
    method_name = site.fetch("enclosing_method")
    klass = Object.const_get(class_name)
    if klass.respond_to?(method_name)
      method_obj = klass.method(method_name)
      args = method_arguments(method_obj, row, candidate_params)
      { ok: true, result: method_obj.call(*args), class: class_name, method: method_name, class_method: true }
    elsif klass.method_defined?(method_name)
      object = klass.new
      candidate_params.each do |param|
        name = param.fetch("name")
        object.public_send("#{name}=", row.fetch(name)) if object.respond_to?(:"#{name}=")
      end
      method_obj = object.method(method_name)
      args = method_arguments(method_obj, row, candidate_params)
      { ok: true, result: method_obj.call(*args), class: class_name, method: method_name, class_method: false }
    else
      { ok: false, error: "method not found #{class_name}##{method_name}" }
    end
  rescue StandardError => error
    { ok: false, error: "#{error.class}: #{error.message}" }
  end

  def cartesian_rows(parameters)
    rows = [{}]
    parameters.each do |param|
      name = param.fetch("name")
      domain = param.fetch("domain")
      return [] unless domain.is_a?(Array) && !domain.empty?

      rows = rows.flat_map { |row| domain.map { |value| row.merge(name => value) } }
      return [] if rows.length > 100_000
    end
    rows
  end

  def extended_row(parameters, rng)
    parameters.each_with_object({}) do |param, row|
      name = param.fetch("name")
      type = param.fetch("type")
      domain = param.fetch("domain")
      row[name] = if type == "Integer"
        if rng.rand < 0.45
          domain.fetch(rng.rand(domain.length))
        else
          rng.rand(-1000..1000)
        end
      elsif type == "String"
        pool = domain + ["", "Manager", "manager ", "sales", "ops", "other", "admin", "member", "東京"]
        domain = pool
        domain.fetch(rng.rand(domain.length))
      else
        domain.fetch(rng.rand(domain.length))
      end
    end
  end

  def decode_itf(value)
    case value
    when Array
      value.map { |item| decode_itf(item) }
    when Hash
      if value.key?("#bigint")
        value.fetch("#bigint").to_i
      elsif value.key?("#tup")
        value.fetch("#tup").map { |item| decode_itf(item) }
      else
        value.transform_values { |item| decode_itf(item) }
      end
    else
      value
    end
  end

  def trace_row(rule, state)
    case rule
    when "leave_authorized"
      {
        "actor_role" => state.fetch("s1History").last,
        "actor_department" => state.fetch("s2History").last,
        "owner_department" => state.fetch("s3History").last
      }
    when "fee_within_limit"
      { "amount" => state.fetch("n1History").last }
    when "balance_sufficient"
      {
        "used" => state.fetch("n1History").last,
        "requested_days" => state.fetch("n2History").last,
        "total" => state.fetch("n3History").last
      }
    when "approval_open"
      { "approved_by_id" => state.fetch("n1History").last }
    else
      nil
    end
  end

  def replay_quint_trace(trace_path, candidates, evaluators, extracted_module, oracle_module)
    document = JSON.parse(File.binread(trace_path))
    states = document.fetch("states")
    final = decode_itf(states.last)
    rules = final.fetch("ruleHistory")
    s1 = final.fetch("s1History")
    s2 = final.fetch("s2History")
    s3 = final.fetch("s3History")
    n1 = final.fetch("n1History")
    n2 = final.fetch("n2History")
    n3 = final.fetch("n3History")
    source_results = final.fetch("sourceHistory")
    extracted_results = final.fetch("extractedHistory")
    oracle_results = final.fetch("oracleHistory")
    length = rules.length
    [s1, s2, s3, n1, n2, n3, source_results, extracted_results, oracle_results].each do |list|
      raise "Quint trace history lengths differ" unless list.length == length
    end
    steps = []
    mismatches = []
    length.times do |index|
      rule = rules.fetch(index)
      candidate = candidates.find { |entry| entry.fetch("function_name") == rule }
      next unless candidate
      state = {
        "s1History" => [s1.fetch(index)],
        "s2History" => [s2.fetch(index)],
        "s3History" => [s3.fetch(index)],
        "n1History" => [n1.fetch(index)],
        "n2History" => [n2.fetch(index)],
        "n3History" => [n3.fetch(index)]
      }
      row = trace_row(rule, state)
      evaluator = evaluators.fetch(rule)
      original = evaluator.call(:original, row)
      extracted = extracted_module.public_send(candidate.fetch("function_name"), *candidate.fetch("parameters").map { |p| row.fetch(p.fetch("name")) })
      oracle = oracle_module.public_send(candidate.fetch("oracle_function"), *candidate.fetch("parameters").map { |p| row.fetch(p.fetch("name")) })
      expected_source = source_results.fetch(index)
      expected_extracted = extracted_results.fetch(index)
      expected_oracle = oracle_results.fetch(index)
      ok = original == expected_source && extracted == expected_extracted && oracle == expected_oracle
      steps << {
        "index" => index, "rule" => rule, "input" => row,
        "model_source" => expected_source, "model_extracted" => expected_extracted, "model_oracle" => expected_oracle,
        "actual_source" => original, "actual_extracted" => extracted, "actual_oracle" => oracle,
        "match" => ok
      }
      mismatches << steps.last unless ok
    end
    {
      "trace_sha256" => sha256_file(trace_path),
      "state_count" => states.length,
      "replayed_count" => steps.length,
      "matched_count" => steps.length - mismatches.length,
      "mismatch_count" => mismatches.length,
      "steps" => steps,
      "mismatches" => mismatches,
      "passed" => !steps.empty? && mismatches.empty?
    }
  end

  def replay_negative_trace(trace_path, candidate, original_evaluator, oracle_module, mutated_expression)
    document = JSON.parse(File.binread(trace_path))
    states = document.fetch("states")
    final = decode_itf(states.last)
    rules = final.fetch("ruleHistory")
    s1 = final.fetch("s1History")
    s2 = final.fetch("s2History")
    s3 = final.fetch("s3History")
    n1 = final.fetch("n1History")
    n2 = final.fetch("n2History")
    n3 = final.fetch("n3History")
    source_results = final.fetch("sourceHistory")
    extracted_results = final.fetch("extractedHistory")
    shape = expression_shape(candidate.fetch("source_expression"))
    mutated = define_expression_method(mutated_expression, candidate.fetch("parameters"), shape)
    steps = []
    mismatches = []
    rules.length.times do |index|
      rule = rules.fetch(index)
      next unless rule == candidate.fetch("function_name")
      state = {
        "s1History" => [s1.fetch(index)], "s2History" => [s2.fetch(index)], "s3History" => [s3.fetch(index)],
        "n1History" => [n1.fetch(index)], "n2History" => [n2.fetch(index)], "n3History" => [n3.fetch(index)]
      }
      row = trace_row(rule, state)
      values = candidate.fetch("parameters").map { |p| row.fetch(p.fetch("name")) }
      actual_source = original_evaluator.call(:original, row)
      actual_mutated = mutated.call(*values)
      actual_oracle = oracle_module.public_send(candidate.fetch("oracle_function"), *values)
      model_source = source_results.fetch(index)
      model_extracted = extracted_results.fetch(index)
      differs = actual_source != actual_mutated
      consistent = model_source == actual_source && model_extracted == actual_mutated && actual_oracle == actual_source
      steps << {
        "index" => index, "input" => row,
        "model_source" => model_source, "model_mutated_extracted" => model_extracted,
        "actual_source" => actual_source, "actual_mutated" => actual_mutated,
        "actual_oracle" => actual_oracle, "differs" => differs, "consistent" => consistent
      }
      mismatches << steps.last unless differs && consistent
    end
    {
      "trace_sha256" => sha256_file(trace_path),
      "mutated_expression" => mutated_expression,
      "step_count" => steps.length,
      "mismatch_free" => mismatches.empty? && !steps.empty?,
      "divergent_count" => steps.count { |step| step.fetch("differs") },
      "witnesses" => steps.select { |step| step.fetch("differs") }.first(5),
      "mismatches" => mismatches,
      "steps" => steps
    }
  end

  def run(job)
    root = job.fetch("root")
    oracle_path = job.fetch("oracle_path")
    extracted_module_path = job.fetch("extracted_module_path")
    load oracle_path
    load extracted_module_path
    oracle_module = Object.const_get(job.fetch("oracle_module", "IndependentExtractionOracle"))
    extracted_module = Object.const_get(job.fetch("extracted_module", "ExtractionDomainRules"))
    candidates = job.fetch("candidates")
    loaded_method_files = load_original_methods(root, job, candidates)
    rng = Random.new(job.fetch("seed", 1).to_i)
    extended_samples = job.fetch("extended_samples", 128).to_i

    prepared = {}
    candidates.each do |candidate|
      function_name = candidate.fetch("function_name")
      shape = expression_shape(candidate.fetch("source_expression"))
      site_evaluators = candidate.fetch("sites").map do |site|
        path = File.join(root, site.dig("source", "path"))
        source = normalize(File.binread(path))
        actual_sha = Digest::SHA256.hexdigest(source)
        raise "source sha256 mismatch for #{site.dig('source', 'path')}" unless actual_sha == site.dig("source", "sha256")

        slice = slice_location(source, site.dig("source"))
        normalized_slice = slice.gsub(/\s+/, " ").strip
        normalized_snippet = site.dig("source", "snippet").to_s.gsub(/\s+/, " ").strip
        raise "source span does not match expression for #{function_name}: #{normalized_slice.inspect} vs #{normalized_snippet.inspect}" unless normalized_slice == normalized_snippet

        method = define_expression_method(slice, candidate.fetch("parameters"), shape)
        {
          "path" => site.dig("source", "path"),
          "category" => site["category"],
          "enclosing_class" => site["enclosing_class"],
          "enclosing_method" => site["enclosing_method"],
          "expression" => slice.strip,
          "method" => method,
          "use_actual_method" => %w[model policy service].include?(site["category"]) && !site["enclosing_method"].to_s.empty?
        }
      end
      prepared[function_name] = { candidate: candidate, shape: shape, sites: site_evaluators }
    end

    evaluate_row = lambda do |candidate, row, include_actual_methods: false|
      values = candidate.fetch("parameters").map { |param| row.fetch(param.fetch("name")) }
      original_site_results = []
      actual_method_results = []
      prepared.fetch(candidate.fetch("function_name")).fetch(:sites).each do |site|
        original_site_results << {
          "path" => site["path"],
          "category" => site["category"],
          "method" => site["enclosing_method"],
          "result" => site["method"].call(*values)
        }
        next unless include_actual_methods && site["use_actual_method"]

        actual_method_results << evaluate_actual_method(site, row, candidate.fetch("parameters")).merge(
          "path" => site["path"], "category" => site["category"],
          "enclosing_class" => site["enclosing_class"], "enclosing_method" => site["enclosing_method"]
        )
      end
      extracted = extracted_module.public_send(candidate.fetch("function_name"), *values)
      oracle = oracle_module.public_send(candidate.fetch("oracle_function"), *values)
      {
        input: row,
        original: original_site_results.map { |entry| entry["result"] },
        original_sites: original_site_results,
        actual_methods: actual_method_results,
        extracted: extracted,
        oracle: oracle
      }
    end

    results = candidates.map do |candidate|
      function_name = candidate.fetch("function_name")
      rows = cartesian_rows(candidate.fetch("parameters"))
      raise "empty declared domain for #{function_name}" if rows.empty?

      exhaustive_failures = []
      true_count = 0
      false_count = 0
      site_method_counts = Hash.new(0)
      rows.each do |row|
        evaluation = evaluate_row.call(candidate, row, include_actual_methods: true)
        original_values = evaluation.fetch(:original).uniq
        mismatched = original_values.length != 1 || original_values.first != evaluation[:extracted] ||
                     evaluation[:extracted] != evaluation[:oracle]
        if mismatched
          exhaustive_failures << evaluation
        end
        if evaluation[:extracted] == true
          true_count += 1
        elsif evaluation[:extracted] == false
          false_count += 1
        else
          exhaustive_failures << evaluation.merge("non_boolean" => evaluation[:extracted])
        end
        evaluation[:actual_methods].each do |method_result|
          site_method_counts["#{method_result['enclosing_class']}.#{method_result['enclosing_method']}"] += 1 if method_result[:ok]
          if !method_result[:ok] || method_result[:result] != evaluation[:extracted]
            exhaustive_failures << evaluation.merge("actual_method_failure" => method_result)
          end
        end
      end
      boundary_results = candidate.fetch("boundary_expectations", []).map do |row|
        input = row.fetch("input")
        actual = extracted_module.public_send(function_name, *candidate.fetch("parameters").map { |p| input.fetch(p.fetch("name")) })
        {
          "input" => input, "expected" => row.fetch("expected"), "actual" => actual,
          "passed" => actual == row.fetch("expected")
        }
      end
      count_ok = true_count == candidate.fetch("expected_true_count") &&
                 false_count == candidate.fetch("expected_false_count")

      extended_failures = Array.new(extended_samples) do
        row = extended_row(candidate.fetch("parameters"), rng)
        evaluation = evaluate_row.call(candidate, row, include_actual_methods: false)
        original_values = evaluation.fetch(:original).uniq
        mismatch = original_values.length != 1 || original_values.first != evaluation[:extracted] ||
                   evaluation[:extracted] != evaluation[:oracle]
        mismatch ? evaluation : nil
      end.compact

      {
        "function_name" => function_name,
        "rule_id" => candidate["rule_id"],
        "source_sites_checked" => prepared.fetch(function_name).fetch(:sites).length,
        "actual_method_invocations" => site_method_counts,
        "domain_size" => rows.length,
        "true_count" => true_count,
        "false_count" => false_count,
        "expected_true_count" => candidate.fetch("expected_true_count"),
        "expected_false_count" => candidate.fetch("expected_false_count"),
        "count_check" => count_ok,
        "exhaustive_passed" => exhaustive_failures.empty?,
        "exhaustive_failures" => exhaustive_failures.first(5),
        "boundary_results" => boundary_results,
        "boundary_passed" => boundary_results.all? { |row| row.fetch("passed") },
        "extended_samples" => extended_samples,
        "extended_passed" => extended_failures.empty?,
        "extended_failures" => extended_failures.first(5),
        "passed" => exhaustive_failures.empty? && boundary_results.all? { |row| row.fetch("passed") } &&
                    count_ok && extended_failures.empty?
      }
    end

    negative_results = Array(job["negative_mutations"] || []).map do |mutation|
      candidate = candidates.find { |entry| entry.fetch("function_name") == mutation.fetch("function_name") }
      raise "negative mutation candidate not found #{mutation['function_name']}" unless candidate

      shape = expression_shape(candidate.fetch("source_expression"))
      mutated_method = define_expression_method(mutation.fetch("mutated_expression"), candidate.fetch("parameters"), shape)
      witness_input = mutation.fetch("witness")
      values = candidate.fetch("parameters").map { |p| witness_input.fetch(p.fetch("name")) }
      evaluation = evaluate_row.call(candidate, witness_input, include_actual_methods: false)
      mutated_result = mutated_method.call(*values)
      domain_rows = cartesian_rows(candidate.fetch("parameters"))
      divergence = domain_rows.filter_map do |row|
        row_values = candidate.fetch("parameters").map { |p| row.fetch(p.fetch("name")) }
        original = extracted_module.public_send(candidate.fetch("function_name"), *row_values)
        mutated = mutated_method.call(*row_values)
        original != mutated ? { "input" => row, "original" => original, "mutated" => mutated } : nil
      end
      witness_ok = evaluation[:original].uniq == [mutation.fetch("expected_original")] &&
                   evaluation[:extracted] == mutation.fetch("expected_original") &&
                   mutated_result == mutation.fetch("expected_mutated") &&
                   evaluation[:oracle] == mutation.fetch("expected_original")
      {
        "id" => mutation.fetch("id"),
        "function_name" => mutation.fetch("function_name"),
        "mutated_expression" => mutation.fetch("mutated_expression"),
        "classification" => mutation.fetch("classification"),
        "witness" => witness_input,
        "expected_original" => mutation.fetch("expected_original"),
        "expected_mutated" => mutation.fetch("expected_mutated"),
        "actual_original" => evaluation[:original].uniq.first,
        "actual_extracted" => evaluation[:extracted],
        "actual_mutated" => mutated_result,
        "witness_passed" => witness_ok,
        "domain_divergence_count" => divergence.length,
        "domain_witnesses" => divergence.first(5),
        "equivalent_claimed" => false,
        "passed" => witness_ok && !divergence.empty?
      }
    end

    outside_results = Array(job["outside_domain_cases"] || []).map do |test_case|
      candidate = candidates.find { |entry| entry.fetch("function_name") == test_case.fetch("function_name") }
      raise "outside-domain candidate not found #{test_case['function_name']}" unless candidate
      next if candidate["source_expression"].to_s.empty?

      shape = expression_shape(candidate.fetch("source_expression"))
      bindings = test_case.fetch("bindings")
      original_expression = prepared.fetch(candidate.fetch("function_name")).fetch(:sites).first.fetch("expression")
      call_expression = candidate.fetch("refactored_call_expression")
      variables = (bindings.keys + shape[:receivers].keys + shape[:direct]).uniq
      values = variables.map do |name|
        value = bindings[name]
        if value.is_a?(Hash)
          Struct.new(*value.keys.map(&:to_sym)).new(*value.values)
        else
          value
        end
      end
      evaluate_raw = lambda do |expression|
        code = <<~RUBY
          module RF03OutsideCase
            class << self
              def call(#{variables.join(', ')})
                (#{expression})
              end
            end
          end
        RUBY
        Object.send(:remove_const, :RF03OutsideCase) if Object.const_defined?(:RF03OutsideCase)
        Object.class_eval(code, "(rf03_outside_case)", 1)
        begin
          Object.const_get(:RF03OutsideCase).call(*values)
        rescue Exception => error # rubocop:disable Lint/RescueException
          [:exception, error.class.name]
        end
      end
      original_outcome = evaluate_raw.call(original_expression)
      extracted_outcome = evaluate_raw.call(call_expression)
      expected_exception = test_case["expected_exception"]
      expected_result = test_case["expected_result"]
      original_ok = if expected_exception
        original_outcome == [:exception, expected_exception]
      else
        !original_outcome.is_a?(Array) && original_outcome == expected_result
      end
      extracted_ok = if expected_exception
        extracted_outcome == [:exception, expected_exception]
      else
        !extracted_outcome.is_a?(Array) && extracted_outcome == expected_result
      end
      {
        "id" => test_case.fetch("id"),
        "function_name" => test_case.fetch("function_name"),
        "bindings" => bindings,
        "expected_exception" => expected_exception,
        "expected_result" => expected_result,
        "original_outcome" => original_outcome.is_a?(Array) ? { "exception" => original_outcome[1] } : { "result" => original_outcome },
        "extracted_call_outcome" => extracted_outcome.is_a?(Array) ? { "exception" => extracted_outcome[1] } : { "result" => extracted_outcome },
        "original_matches_expected" => original_ok,
        "extracted_matches_expected" => extracted_ok,
        "passed" => original_ok && extracted_ok,
        "note" => test_case["note"]
      }
    end

    evaluator_map = candidates.to_h do |candidate|
      [
        candidate.fetch("function_name"),
        lambda do |_mode, row|
          prepared.fetch(candidate.fetch("function_name")).fetch(:sites).first.fetch("method").call(
            *candidate.fetch("parameters").map { |param| row.fetch(param.fetch("name")) }
          )
        end
      ]
    end

    quint_trace = if job["quint_trace_path"] && File.file?(job["quint_trace_path"])
      replay_quint_trace(job.fetch("quint_trace_path"), candidates, evaluator_map, extracted_module, oracle_module)
    end

    quint_negative_trace = if job["quint_negative_trace"]
      spec = job.fetch("quint_negative_trace")
      candidate = candidates.find { |entry| entry.fetch("function_name") == spec.fetch("function_name") }
      negative_candidate = spec["candidate_override"] || candidate
      # Build an override candidate carrying the mutated expression source shape.
      original_evaluator = evaluator_map.fetch(negative_candidate.fetch("function_name"))
      replay_negative_trace(
        spec.fetch("trace_path"), negative_candidate, original_evaluator, oracle_module,
        spec.fetch("mutated_expression")
      ).merge("id" => spec["id"], "classification" => spec["classification"])
    end

    {
      "schema_version" => 1,
      "kind" => "rails_formal_extraction_equivalence_cruby_runtime",
      "status" => "completed",
      "ruby_version" => RUBY_VERSION,
      "ruby_platform" => RUBY_PLATFORM,
      "loaded_method_files" => loaded_method_files,
      "source_expression_evaluation" => "actual source span text compiled/evaluated by CRuby",
      "candidates" => results,
      "negative_mutations" => negative_results,
      "outside_domain_cases" => outside_results,
      "quint_trace_replay" => quint_trace,
      "quint_negative_trace_replay" => quint_negative_trace,
      "totals" => {
        "exhaustive_cases" => results.sum { |entry| entry.fetch("domain_size") },
        "extended_pbt_cases" => results.sum { |entry| entry.fetch("extended_samples") },
        "candidate_failures" => results.count { |entry| !entry.fetch("passed") },
        "negative_failures" => negative_results.count { |entry| !entry.fetch("passed") },
        "outside_domain_failures" => outside_results.count { |entry| entry && !entry.fetch("passed") }
      }
    }
  end
end

if $PROGRAM_NAME == __FILE__
  options = {}
  OptionParser.new do |parser|
    parser.banner = "Usage: ruby tools/extraction_equivalence_runtime_runner.rb --job JOB.json"
    parser.on("--job PATH", "Runtime job JSON path") { |value| options[:job] = value }
  end.parse!
  abort "--job PATH is required" unless options[:job]
  begin
    job = JSON.parse(File.binread(options.fetch(:job)))
    result = RF03RuntimeRunner.run(job)
    puts JSON.generate(result)
    0
  rescue StandardError => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_extraction_equivalence_cruby_runtime",
      "status" => "error",
      "error" => "#{error.class}: #{error.message}",
      "backtrace" => Array(error.backtrace).first(8)
    )
    1
  end
end
