# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"
require_relative "domain_synthesis"
require_relative "rails_witness_adapter"

module RailsFormal
  # Executes verified version-space witnesses against a real Ruby implementation
  # and feeds only the observed return value back into the next synthesis round.
  module VersionSpaceCEGIS
    module_function

    RUNTIME_RUNNER = <<~'RUBY'.freeze
      require "json"
      file, class_name, method_name = ARGV
      args = JSON.parse(STDIN.read)
      trace = []
      tracepoint = nil
      begin
        require file
        target = class_name.split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
        method = target.method(method_name)
        method_source = method.source_location && File.realpath(method.source_location.first)
        tracepoint = TracePoint.new(:call, :return) do |event|
          next unless event.method_id == method.name && event.defined_class == method.owner &&
                      method_source && File.expand_path(event.path) == method_source

          trace << { "event" => event.event.to_s, "method" => event.method_id.to_s,
                     "source_file" => File.basename(event.path), "source_line" => event.lineno }
        end
        value = nil
        tracepoint.enable { value = target.public_send(method_name, *args) }
        unless trace.any? { |event| event["event"] == "call" } && trace.any? { |event| event["event"] == "return" }
          warn JSON.generate("status" => "trace_incomplete", "trace" => trace)
          exit 5
        end
        unless value == true || value == false
          warn JSON.generate("status" => "unsupported_output", "class" => value.class.name, "trace" => trace)
          exit 3
        end
        STDOUT.write(JSON.generate("status" => "observed", "result" => value, "trace" => trace))
      rescue StandardError => error
        warn JSON.generate("status" => "runtime_error", "class" => error.class.name, "trace" => trace)
        exit 4
      ensure
        tracepoint&.disable
      end
    RUBY

    def run(spec:, impl_file:, impl_class:, impl_method:, max_rounds: 8, distinguisher: PolicyExpressionDistinguisher,
            rails_root: nil)
      validate_spec!(spec, impl_class, impl_method)
      raise ArgumentError, "max_rounds must be a positive integer" unless max_rounds.is_a?(Integer) && max_rounds.positive?

      source = File.realpath(impl_file)
      initial_source_sha = Digest::SHA256.file(source).hexdigest
      rows = Marshal.load(Marshal.dump(spec.fetch("rows")))
      expressions = spec.fetch("expressions")
      rounds = []
      status = "inconclusive_budget"
      analysis = analyze(expressions, rows, spec, distinguisher)
      initial_observation_checks = verify_initial_observations(
        source: source, initial_source_sha: initial_source_sha, rows: rows, spec: spec,
        variable_names: analysis.fetch("variable_types").keys, impl_class: impl_class,
        impl_method: impl_method, rails_root: rails_root
      )
      invalid_initial = initial_observation_checks.find { |check| check.fetch("status") != "matched" }
      if invalid_initial
        status = invalid_initial.fetch("status")
        return {
          "schema_version" => 1,
          "kind" => "rails_formal_version_space_cegis",
          "status" => status,
          "converged" => false,
          "source" => { "path" => source, "sha256" => initial_source_sha,
                        "sha256_after" => Digest::SHA256.file(source).hexdigest },
          "input_spec_sha256" => Digest::SHA256.hexdigest(JSON.generate(spec)),
          "orchestrator_sha256" => Digest::SHA256.file(__FILE__).hexdigest,
          "runtime_runner_sha256" => Digest::SHA256.hexdigest(RUNTIME_RUNNER),
          "runtime" => { "ruby" => ruby_version, "execution" => "isolated_subprocess" },
          "solver" => solver_metadata,
          "stop_reason" => status,
          "initial_observation_checks" => initial_observation_checks,
          "rounds" => [],
          "rounds_executed" => 0,
          "rows_initial" => spec.fetch("rows").length,
          "rows_after" => rows.length,
          "rows_sha256_after" => Digest::SHA256.hexdigest(JSON.generate(rows)),
          "final_analysis" => analysis,
          "remaining_candidates" => Array(analysis["consistent"]),
          "realization_boundary" => "Boolean, integer, and observed-string variables with no declarative DB/business constraints are concretized; opaque constraints and set abstractions fail closed",
          "scope" => "only the supplied candidate set and declared allowed domain; runtime observations do not establish business-norm approval",
          "normative_approved" => false
        }
      end
      max_rounds.times do |index|
        analysis = analyze(expressions, rows, spec, distinguisher) if index.positive?
        pair = verified_distinguishing_pair(analysis)
        unless pair
          status = terminal_status(analysis)
          break
        end
        if spec["witness_adapter"] && spec.key?("runtime_arguments") &&
            (!spec["runtime_arguments"].all? { |name| analysis.fetch("variable_types").key?(name) })
          raise ArgumentError, "runtime_arguments must name analyzed policy variables"
        end

        witness = pair.fetch("witness")
        if spec["witness_adapter"] && has_unbound_constraints?(spec)
          status = "unknown_constraints_not_bound_to_schema"
          rounds << round_summary(index, pair, witness, nil, nil, initial_source_sha, status)
          break
        end
        concrete_values = if spec["witness_adapter"]
          realize_runtime_values(witness, analysis.fetch("variable_types"), rows)
        else
          values = realize_witness(witness, analysis.fetch("variable_types"), spec, rows)
          values && analysis.fetch("variable_types").keys.zip(values).to_h
        end
        args = if spec["witness_adapter"] && concrete_values
          runtime_arguments = spec.fetch("runtime_arguments", analysis.fetch("variable_types").keys)
          runtime_arguments.map { |name| concrete_values.fetch(name) }
        else
          concrete_values && analysis.fetch("variable_types").keys.map { |name| concrete_values.fetch(name) }
        end
        unless args
          status = "unrealizable_witness"
          rounds << round_summary(index, pair, witness, nil, nil, initial_source_sha, "unrealizable_witness")
          break
        end

        before_sha = Digest::SHA256.file(source).hexdigest
        unless before_sha == initial_source_sha
          status = "implementation_changed"
          rounds << round_summary(index, pair, witness, args, nil, before_sha, status)
          break
        end

        runtime = if spec["witness_adapter"]
          unless rails_root
            status = "unknown_rails_root_required"
            rounds << round_summary(index, pair, witness, args, nil, before_sha, status)
            break
          end
          adapter = spec.fetch("witness_adapter").merge("baseline_variables" => analysis.fetch("variable_types").keys - witness.keys)
          RailsWitnessAdapter.check(root: rails_root, adapter: adapter, witness: witness,
            baseline_values: rows.first.fetch("values"),
            implementation: { "file" => source, "class" => impl_class, "method" => impl_method,
              "arguments" => spec.fetch("runtime_arguments", analysis.fetch("variable_types").keys) },
            runtime_args: args)
        else
          execute(source, impl_class, impl_method, args)
        end
        after_sha = Digest::SHA256.file(source).hexdigest
        if after_sha != initial_source_sha
          status = "implementation_changed"
          rounds << round_summary(index, pair, witness, args, runtime, after_sha, status)
          break
        end
        unless runtime["status"] == "observed" && [true, false].include?(runtime["result"])
          status = if runtime["status"] == "rejected"
            "unrealizable_witness"
          elsif runtime["status"] == "runtime_error"
            "runtime_error"
          elsif runtime["status"] == "trace_incomplete"
            "runtime_trace_incomplete"
          else
            "unsupported_runtime_output"
          end
          rounds << round_summary(index, pair, witness, args, runtime, after_sha, status)
          break
        end

        observation_id = Digest::SHA256.hexdigest(JSON.generate([
          initial_source_sha, index, witness, runtime.fetch("result"), pair.fetch("left"), pair.fetch("right")
        ]))
        rows << { "values" => concrete_values, "result" => runtime.fetch("result"), "observation_id" => observation_id }
        rounds << round_summary(index, pair, witness, args, runtime, after_sha, "observation_added").merge(
          "observation_id" => observation_id,
          "rows_sha256_after" => Digest::SHA256.hexdigest(JSON.generate(rows))
        )
        status = "inconclusive_budget"
      end

      if status == "inconclusive_budget" && rounds.all? { |round| round["status"] == "observation_added" }
        analysis = analyze(expressions, rows, spec, distinguisher)
        status = if verified_distinguishing_pair(analysis)
          "inconclusive_budget"
        else
          terminal_status(analysis)
        end
      elsif status == "inconclusive_budget" && rounds.any? { |round| round["status"] != "observation_added" }
        status = rounds.last.fetch("status")
      elsif rounds.any? { |round| round["status"] != "observation_added" }
        status = rounds.last.fetch("status")
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_version_space_cegis",
        "status" => status,
        "converged" => %w[converged_for_supplied_candidates].include?(status),
        "source" => { "path" => source, "sha256" => initial_source_sha, "sha256_after" => Digest::SHA256.file(source).hexdigest },
        "input_spec_sha256" => Digest::SHA256.hexdigest(JSON.generate(spec)),
        "orchestrator_sha256" => Digest::SHA256.file(__FILE__).hexdigest,
        "runtime_runner_sha256" => Digest::SHA256.hexdigest(RUNTIME_RUNNER),
        "runtime" => { "ruby" => ruby_version, "execution" => "isolated_subprocess" },
        "solver" => solver_metadata,
        "stop_reason" => status,
        "rounds" => rounds,
        "initial_observation_checks" => initial_observation_checks,
        "rounds_executed" => rounds.length,
        "rows_initial" => spec.fetch("rows").length,
        "rows_after" => rows.length,
        "rows_sha256_after" => Digest::SHA256.hexdigest(JSON.generate(rows)),
        "final_analysis" => analysis,
        "remaining_candidates" => Array(analysis && analysis["consistent"]),
        "realization_boundary" => "Boolean, integer, and observed-string variables with no declarative DB/business constraints are concretized; opaque constraints and set abstractions fail closed",
        "scope" => "only the supplied candidate set and declared allowed domain; runtime observations do not establish business-norm approval",
        "normative_approved" => false
      }
    end

    def analyze(expressions, rows, spec, distinguisher)
      DomainSynthesis::VersionSpace.new(
        expressions: expressions, rows: rows, grammar: spec["grammar"], budget: spec["budget"],
        allowed_domain: spec["allowed_domain"], constraints: spec["constraints"],
        assumptions: spec["assumptions"], distinguisher: distinguisher
      ).analyze
    end
    private_class_method :analyze

    # Caller-supplied seed rows influence which candidates survive. Before
    # using their labels, verify every row against the selected real oracle.
    # This prevents a fabricated starting observation from steering CEGIS.
    def verify_initial_observations(source:, initial_source_sha:, rows:, spec:, variable_names:,
                                    impl_class:, impl_method:, rails_root:)
      runtime_arguments = spec.fetch("runtime_arguments", variable_names)
      rows.each_with_index.map do |row, index|
        values = row.fetch("values")
        args = runtime_arguments.map { |name| values.fetch(name) }
        before_sha = Digest::SHA256.file(source).hexdigest
        if before_sha != initial_source_sha
          next { "row_index" => index, "status" => "implementation_changed",
                 "expected_result" => row.fetch("result"), "implementation_sha256" => before_sha }
        end

        runtime = if spec["witness_adapter"]
          unless rails_root
            next { "row_index" => index, "status" => "unknown_rails_root_required",
                   "expected_result" => row.fetch("result"), "implementation_sha256" => before_sha }
          end
          adapter = spec.fetch("witness_adapter")
          RailsWitnessAdapter.check(
            root: rails_root, adapter: adapter, witness: values, baseline_values: values,
            implementation: { "file" => source, "class" => impl_class, "method" => impl_method,
                              "arguments" => runtime_arguments }, runtime_args: args
          )
        else
          execute(source, impl_class, impl_method, args)
        end

        after_sha = Digest::SHA256.file(source).hexdigest
        status = if after_sha != initial_source_sha
          "implementation_changed"
        elsif runtime["status"] == "observed" && runtime["result"] == row.fetch("result")
          "matched"
        elsif runtime["status"] == "observed"
          "initial_observation_mismatch"
        elsif runtime["status"] == "rejected"
          "unrealizable_witness"
        elsif runtime["status"] == "runtime_error"
          "runtime_error"
        elsif runtime["status"] == "trace_incomplete"
          "runtime_trace_incomplete"
        elsif runtime["status"] == "unsupported_output"
          "unsupported_runtime_output"
        else
          "initial_observation_#{runtime.fetch('status', 'unknown')}"
        end
        { "row_index" => index, "status" => status,
          "expected_result" => row.fetch("result"), "runtime_observation" => runtime,
          "implementation_sha256_before" => before_sha,
          "implementation_sha256_after" => after_sha }
      end
    rescue KeyError => error
      [{ "status" => "invalid_initial_observation", "reason" => error.message }]
    end
    private_class_method :verify_initial_observations

    def verified_distinguishing_pair(analysis)
      return unless analysis && analysis.dig("semantic_uniqueness", "status") == "distinguishable_over_allowed_domain"

      Array(analysis.dig("semantic_uniqueness", "pairs")).find do |pair|
        pair["status"] == "distinguishable" && pair.dig("witness_verification", "status") == "verified"
      end
    end
    private_class_method :verified_distinguishing_pair

    def terminal_status(analysis)
      return "solver_unavailable" if analysis&.dig("semantic_uniqueness", "status") == "solver_unavailable"
      return analysis.dig("semantic_uniqueness", "status") if analysis &&
        !%w[single_consistent_candidate pairwise_equivalent_over_allowed_domain].include?(analysis.dig("semantic_uniqueness", "status"))

      "converged_for_supplied_candidates"
    end
    private_class_method :terminal_status

    def realize_witness(witness, variable_types, spec, rows)
      allowed_domain = spec["allowed_domain"].is_a?(Hash) ? spec["allowed_domain"] : {}
      return unless Array(spec["constraints"]).empty? && Array(spec["assumptions"]).empty? &&
                    Array(allowed_domain["database_constraints"]).empty? &&
                    Array(allowed_domain["business_assumptions"]).empty?
      return unless witness.is_a?(Hash) && (witness.keys - variable_types.keys).empty?

      names = variable_types.keys
      values = names.map do |name|
        value = witness.fetch(name) do
          rows.first.fetch("values").fetch(name) { return }
        end
        type = variable_types.fetch(name)
        next value if type == "bool" && [true, false].include?(value)
        next value if type == "int" && value.is_a?(Integer)
        next(value == "true") if type == "bool" && %w[true false].include?(value.to_s)
        next(value.to_i) if type == "int" && value.to_s.match?(/\A-?\d+\z/)
        next value if type == "str" && value.is_a?(String) && value != PolicyExpressionDistinguisher::UNSEEN_STRING_MARKER
        return
      end
      values
    end
    private_class_method :realize_witness

    def realize_runtime_values(witness, variable_types, rows)
      return unless witness.is_a?(Hash) && (witness.keys - variable_types.keys).empty?
      variable_types.to_h do |name, type|
        value = witness.fetch(name) { rows.first.fetch("values").fetch(name) { return } }
        normalized = if type == "bool" && [true, false].include?(value)
          value
        elsif type == "bool" && %w[true false].include?(value.to_s)
          value.to_s == "true"
        elsif type == "int" && value.is_a?(Integer)
          value
        elsif type == "int" && value.to_s.match?(/\A-?\d+\z/)
          value.to_i
        elsif type == "str" && value.is_a?(String) && value != PolicyExpressionDistinguisher::UNSEEN_STRING_MARKER
          value
        else
          return
        end
        [name, normalized]
      end
    end
    private_class_method :realize_runtime_values

    def has_unbound_constraints?(spec)
      domain = spec["allowed_domain"].is_a?(Hash) ? spec["allowed_domain"] : {}
      !Array(spec["constraints"]).empty? || !Array(spec["assumptions"]).empty? ||
        !Array(domain["database_constraints"]).empty? || !Array(domain["business_assumptions"]).empty?
    end
    private_class_method :has_unbound_constraints?

    def execute(source, klass, method, args)
      argv = [RbConfig.ruby, "-e", RUNTIME_RUNNER, source, klass, method]
      out, err, process = Open3.capture3(*argv, stdin_data: JSON.generate(args))
      parsed = JSON.parse(out) unless out.empty?
      parsed ||= JSON.parse(err) unless err.empty?
      parsed ||= { "status" => "runtime_error", "class" => "MissingRuntimeResult" }
      parsed.merge(
        "exit_code" => process.exitstatus,
        "argv" => argv,
        "trace_sha256" => parsed.key?("trace") ? Digest::SHA256.hexdigest(JSON.generate(parsed.fetch("trace"))) : nil,
        "stdout_sha256" => Digest::SHA256.hexdigest(out),
        "stderr_sha256" => Digest::SHA256.hexdigest(err)
      )
    rescue JSON::ParserError
      { "status" => "runtime_error", "class" => "InvalidRuntimeReport", "exit_code" => process&.exitstatus,
        "argv" => argv, "stdout_sha256" => Digest::SHA256.hexdigest(out.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(err.to_s) }
    end
    private_class_method :execute

    def round_summary(index, pair, witness, args, runtime, source_sha, status)
      {
        "round" => index + 1,
        "pair" => { "left" => pair["left"], "right" => pair["right"], "solver" => pair["solver"],
                    "script_sha256" => pair["script_sha256"] },
        "witness" => witness,
        "input" => args,
        "implementation_sha256" => source_sha,
        "runtime_observation" => runtime,
        "status" => status
      }
    end
    private_class_method :round_summary

    def validate_spec!(spec, impl_class, impl_method)
      raise ArgumentError, "spec must be an object" unless spec.is_a?(Hash)
      raise ArgumentError, "expressions must be nonempty strings" unless spec["expressions"].is_a?(Array) &&
        !spec["expressions"].empty? && spec["expressions"].all? { |entry| entry.is_a?(String) && !entry.empty? }
      raise ArgumentError, "rows must contain typed values and Boolean results" unless spec["rows"].is_a?(Array) &&
        !spec["rows"].empty? && spec["rows"].all? do |row|
          row.is_a?(Hash) && row["values"].is_a?(Hash) && !row["values"].empty? && [true, false].include?(row["result"])
        end
      raise ArgumentError, "implementation class and method are required" unless
        impl_class.is_a?(String) && impl_class.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) &&
        impl_method.is_a?(String) && impl_method.match?(/\A[a-z_]\w*[!?]?\z/)
      if spec.key?("runtime_arguments")
        variables = spec["rows"].flat_map { |row| row.fetch("values").keys }.uniq
        raise ArgumentError, "runtime_arguments must be unique known variable names" unless
          spec["runtime_arguments"].is_a?(Array) && spec["runtime_arguments"].uniq == spec["runtime_arguments"] &&
          spec["runtime_arguments"].all? { |name| variables.include?(name) }
      end
    end
    private_class_method :validate_spec!

    def ruby_version
      output, status = Open3.capture2(RbConfig.ruby, "--version")
      status.success? ? output.strip : nil
    end
    private_class_method :ruby_version

    def solver_metadata
      executable = ENV.fetch("Z3_BIN", "z3")
      output, status = Open3.capture2e(executable, "--version")
      { "executable" => executable, "version" => status.success? ? output.strip : nil,
        "version_probe_exit_code" => status.exitstatus }
    rescue SystemCallError => error
      { "executable" => executable, "version" => nil, "version_probe_error" => error.class.name }
    end
    private_class_method :solver_metadata
  end
end
