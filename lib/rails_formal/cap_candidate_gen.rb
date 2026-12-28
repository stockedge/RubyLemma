# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require_relative "gen_audit"

module RailsFormal
  # W175 (Capability 4): finite-family version-space candidate generation,
  # isolated-subprocess CEGIS, and a non-normative hypothesis gate.
  module CapCandidateGen
    WORK_ID = "W175"
    KIND = "rails_formal_capability4_candidate_gen"
    CERTIFICATE_FILENAME = "cap_candidate_gen_certificate.lean"
    ORACLE_FILENAME = "cap_candidate_gen_oracle.rb"

    FAMILIES = {
      "discount_rounding" => {
        "description" => "Integer price discount rounding: final-price vs discount rounding",
        "input_kind" => :int_pair,
        "output_kind" => :int,
        "input_type" => "Prod Int Int",
        "output_type" => "Int",
        "candidates" => [
          {
            "id" => "round_down_final",
            "expression" => "price * (100 - rate) / 100",
            "lean" => "(fun (x : Prod Int Int) => x.1 * (100 - x.2) / 100)",
            "call" => lambda do |input|
              price, rate = input
              (price * (100 - rate)) / 100
            end
          },
          {
            "id" => "round_down_discount",
            "expression" => "price - price * rate / 100",
            "lean" => "(fun (x : Prod Int Int) => x.1 - x.1 * x.2 / 100)",
            "call" => lambda do |input|
              price, rate = input
              price - (price * rate) / 100
            end
          }
        ],
        "default_observations" => [
          { "input" => [1000, 10], "output" => 900 },
          { "input" => [2000, 20], "output" => 1600 },
          { "input" => [5000, 50], "output" => 2500 },
          { "input" => [1000, 0], "output" => 1000 }
        ],
        "witness_domain" => lambda do |observations|
          rates = observations.filter_map do |obs|
            input = obs["input"]
            input.is_a?(Array) && input[1].is_a?(Integer) ? input[1] : nil
          end.uniq
          rates = [10, 20, 50, 0] if rates.empty?
          rates.flat_map { |rate| (100..120).map { |price| [price, rate] } }
        end
      },
      "boolean_policy" => {
        "description" => "Boolean policy candidates: conjunction vs disjunction",
        "input_kind" => :bool_pair,
        "output_kind" => :bool,
        "input_type" => "Prod Bool Bool",
        "output_type" => "Bool",
        "candidates" => [
          {
            "id" => "admin_and_active",
            "expression" => "admin && active",
            "lean" => "(fun (x : Prod Bool Bool) => x.1 && x.2)",
            "call" => ->(input) { input[0] && input[1] }
          },
          {
            "id" => "admin_or_active",
            "expression" => "admin || active",
            "lean" => "(fun (x : Prod Bool Bool) => x.1 || x.2)",
            "call" => ->(input) { input[0] || input[1] }
          }
        ],
        "default_observations" => [
          { "input" => [true, true], "output" => true },
          { "input" => [false, false], "output" => false }
        ],
        "witness_domain" => lambda do |_observations|
          [[true, false], [false, true], [true, true], [false, false]]
        end
      },
      "string_predicate" => {
        "description" => "String predicate candidates: prefix, length, and non-empty",
        "input_kind" => :string,
        "output_kind" => :bool,
        "input_type" => "String",
        "output_type" => "Bool",
        "candidates" => [
          {
            "id" => "prefix_admin",
            "expression" => "value.start_with?(\"admin\")",
            "lean" => "(fun (s : String) => s.toList.take 5 == \"admin\".toList)",
            "call" => ->(input) { input.start_with?("admin") }
          },
          {
            "id" => "length_at_least_five",
            "expression" => "value.length >= 5",
            "lean" => "(fun (s : String) => decide (5 <= s.length))",
            "call" => ->(input) { input.length >= 5 }
          },
          {
            "id" => "non_empty",
            "expression" => "!value.empty?",
            "lean" => "(fun (s : String) => !s.isEmpty)",
            "call" => ->(input) { !input.empty? }
          }
        ],
        "default_observations" => [
          { "input" => "admin", "output" => true },
          { "input" => "", "output" => false },
          { "input" => "ab", "output" => false }
        ],
        "witness_domain" => lambda do |_observations|
          ["guest", "hello", "adminx", "adm", "root", "admin", ""]
        end
      },
      "family_inadequate" => {
        "description" => "Declared linear family missing the true oracle rule",
        "input_kind" => :int,
        "output_kind" => :int,
        "input_type" => "Int",
        "output_type" => "Int",
        "candidates" => [
          {
            "id" => "constant_zero",
            "expression" => "0",
            "lean" => "(fun (_x : Int) => 0)",
            "call" => ->(_input) { 0 }
          },
          {
            "id" => "identity",
            "expression" => "x",
            "lean" => "(fun (x : Int) => x)",
            "call" => ->(input) { input }
          }
        ],
        "default_observations" => [],
        "witness_domain" => lambda do |_observations|
          [0, 1, 2, 3, 4, 5]
        end
      }
    }.freeze

    ORACLE_RUNNER = <<~'RUBY'.freeze
      require "json"
      file, class_name, method_name = ARGV
      begin
        input = JSON.parse(STDIN.read)
        load file
        target = class_name.split("::").reduce(Object) { |scope, part| scope.const_get(part, false) }
        args = input.is_a?(Array) ? input : [input]
        value = target.method(method_name).call(*args)
        STDOUT.write(JSON.generate("status" => "observed", "result" => value,
          "ruby_version" => RUBY_VERSION, "pid" => Process.pid))
      rescue StandardError, ScriptError => error
        STDOUT.write(JSON.generate("status" => "oracle_error", "class" => error.class.name,
          "message" => error.message, "ruby_version" => RUBY_VERSION, "pid" => Process.pid))
        exit 1
      end
    RUBY

    module_function

    def run(spec = nil, output_dir: nil, spec_path: nil, **options)
      spec = options[:spec] if spec.nil? && options.key?(:spec)
      output_dir = options[:output_dir] if output_dir.nil? && options.key?(:output_dir)
      raise ArgumentError, "spec is required" if spec.nil?
      raise ArgumentError, "output_dir is required" if output_dir.nil? || output_dir.to_s.empty?

      spec = JSON.parse(spec) if spec.is_a?(String)
      raise ArgumentError, "spec must be a JSON object" unless spec.is_a?(Hash)

      spec = JSON.parse(JSON.generate(spec))
      family = spec["family"]
      raise ArgumentError, "unknown family: #{family.inspect}" unless FAMILIES.key?(family)

      config = FAMILIES.fetch(family)
      dir = File.expand_path(output_dir.to_s)
      FileUtils.mkdir_p(dir)
      oracle = resolve_oracle(spec, dir, spec_path)
      observations = parse_observations(spec, config)
      witness_domain = resolve_witness_domain(spec, config, observations)
      candidates = build_candidates(config)
      max_rounds = spec.key?("max_rounds") ? spec["max_rounds"] : candidates.length + 1
      unless max_rounds.is_a?(Integer) && max_rounds.positive?
        raise ArgumentError, "max_rounds must be a positive integer"
      end

      rounds = []
      witness_history = []
      oracle_executions = []
      status = nil
      reason = nil

      loop do
        survivors = consistent_candidates(candidates, observations)
        if survivors.empty?
          status = "family_inadequate"
          reason = "empty_version_space_against_declared_family"
          break
        end
        if survivors.length == 1
          status = "converged_hypothesis"
          reason = "unique_survivor_within_declared_family"
          break
        end
        if rounds.length >= max_rounds
          status = "unknown"
          reason = "cegis_round_budget_exhausted"
          break
        end

        witness = find_distinguishing_witness(survivors, witness_domain)
        unless witness
          status = "unknown"
          reason = "no_distinguishing_witness_in_bounded_domain"
          break
        end
        witness_history << witness

        if oracle.nil?
          status = "ambiguous_with_witness"
          reason = "distinguishing_witness_found_without_oracle_configuration"
          break
        end

        oracle_result = run_oracle(oracle, config, witness["input"])
        oracle_executions << oracle_result
        round = {
          "round" => rounds.length + 1,
          "witness" => witness,
          "surviving_candidate_ids_before" => survivors.map { |candidate| candidate["id"] },
          "oracle" => oracle_result,
          "status" => nil
        }

        unless oracle_result["status"] == "observed"
          round["status"] = oracle_result["status"]
          rounds << round
          status = "oracle_error"
          reason = "isolated_oracle_execution_failed"
          break
        end

        observation = { "input" => deep_dup(witness["input"]), "output" => oracle_result["result"] }
        observations << observation
        round["observation_added"] = observation
        round["status"] = "observation_added"
        rounds << round
      end

      final_survivors = consistent_candidates(candidates, observations)
      certificate_source = build_certificate(
        config, candidates, observations, final_survivors.map { |candidate| candidate["id"] }, witness_history
      )
      certificate = verify_certificate(certificate_source, dir, CERTIFICATE_FILENAME)
      certificate_proved = certificate["status"] == "proved"

      if %w[converged_hypothesis ambiguous_with_witness].include?(status)
        if certificate_proved
          result = "proved"
        else
          status = "unknown"
          reason = "lean_certificate_not_proved"
          result = "unknown"
        end
      else
        result = "unknown"
      end

      {
        "kind" => KIND,
        "work_id" => WORK_ID,
        "family" => family,
        "status" => status,
        "reason" => reason,
        "result" => result,
        "verification_status" => certificate_proved ? "proved" : "unknown",
        "certificate_status" => certificate["status"],
        "declared_family" => {
          "name" => family,
          "description" => config["description"],
          "candidates" => candidates.map do |candidate|
            { "id" => candidate["id"], "expression" => candidate["expression"] }
          end
        },
        "observations" => observations,
        "rounds" => rounds,
        "rounds_executed" => rounds.length,
        "witnesses" => witness_history,
        "witness" => witness_history.last,
        "surviving_candidates" => final_survivors.map do |candidate|
          { "id" => candidate["id"], "expression" => candidate["expression"] }
        end,
        "remaining_candidates" => final_survivors.map { |candidate| candidate["expression"] },
        "oracle_configured" => !oracle.nil?,
        "oracle_executions" => oracle_executions,
        "certificate" => certificate,
        "certificate_file" => File.join(dir, CERTIFICATE_FILENAME),
        "certificate_source_sha256" => Digest::SHA256.hexdigest(certificate_source),
        "result_dir" => dir,
        "normative_approved" => false,
        "human_signed" => false,
        "open_world_true_business_intent" => "unknown",
        "unbounded_hypothesis_completeness" => "unknown",
        "ruby_version" => RUBY_VERSION
      }
    end

    def generate(spec = nil, output_dir: nil, spec_path: nil, **options)
      run(spec, output_dir: output_dir, spec_path: spec_path, **options)
    end

    def verify_certificate(text, output_dir, filename = CERTIFICATE_FILENAME)
      dir = File.expand_path(output_dir.to_s)
      FileUtils.mkdir_p(dir)
      GenAudit.verify(dir, filename, text)
    end

    def build_candidates(config)
      config.fetch("candidates").map do |candidate|
        {
          "id" => candidate.fetch("id"),
          "expression" => candidate.fetch("expression"),
          "lean" => candidate.fetch("lean"),
          "call" => candidate.fetch("call")
        }
      end
    end

    def parse_observations(spec, config)
      raw = spec.key?("observations") ? spec["observations"] : config["default_observations"]
      raise ArgumentError, "observations must be an array" unless raw.is_a?(Array)

      raw.map do |entry|
        unless entry.is_a?(Hash) && entry.key?("input") && entry.key?("output")
          raise ArgumentError, "observation must contain input and output"
        end

        validate_input!(config, entry["input"])
        unless valid_output_kind?(config, entry["output"])
          raise ArgumentError, "invalid observation output for family #{config["description"]}"
        end

        { "input" => deep_dup(entry["input"]), "output" => entry["output"] }
      end
    end

    def resolve_witness_domain(spec, config, observations)
      if spec.key?("witness_candidates")
        raw = spec["witness_candidates"]
        raise ArgumentError, "witness_candidates must be an array" unless raw.is_a?(Array)
        raw.each { |input| validate_input!(config, input) }
        return raw.map { |input| deep_dup(input) }
      end

      config.fetch("witness_domain").call(observations).map { |input| deep_dup(input) }
    end

    def resolve_oracle(spec, output_dir, spec_path)
      raw = spec["oracle"]
      if raw.nil?
        return nil unless spec["oracle_file"] || spec["oracle_source"]

        raw = {
          "file" => spec["oracle_file"],
          "source" => spec["oracle_source"],
          "class" => spec["oracle_class"],
          "method" => spec["oracle_method"]
        }
      end
      raise ArgumentError, "oracle must be an object" unless raw.is_a?(Hash)

      class_name = raw["class"] || raw["class_name"]
      method_name = raw["method"] || raw["method_name"]
      unless class_name.is_a?(String) && method_name.is_a?(String)
        raise ArgumentError, "oracle requires class and method"
      end

      file = raw["file"]
      source = raw["source"]
      if file.nil? && source.nil?
        raise ArgumentError, "oracle requires file or source"
      end
      if file && source
        raise ArgumentError, "oracle cannot specify both file and source"
      end

      if source
        raise ArgumentError, "oracle source must be a string" unless source.is_a?(String)

        path = File.join(File.expand_path(output_dir), ORACLE_FILENAME)
        File.write(path, source)
      else
        raise ArgumentError, "oracle file must be a string" unless file.is_a?(String)

        base = spec_path ? File.dirname(File.expand_path(spec_path)) : Dir.pwd
        path = File.expand_path(file, base)
      end
      raise ArgumentError, "oracle file not found: #{path}" unless File.file?(path)

      { "file" => File.realpath(path), "class" => class_name, "method" => method_name }
    end

    def validate_input!(config, input)
      valid = case config["input_kind"]
              when :int_pair
                input.is_a?(Array) && input.length == 2 && input.all? { |v| v.is_a?(Integer) }
              when :bool_pair
                input.is_a?(Array) && input.length == 2 &&
                  input.all? { |v| v == true || v == false }
              when :int
                input.is_a?(Integer)
              when :string
                input.is_a?(String)
              else
                false
              end
      raise ArgumentError, "invalid input for family #{config["description"]}" unless valid

      input
    end

    def valid_output_kind?(config, value)
      case config["output_kind"]
      when :int then value.is_a?(Integer)
      when :bool then value == true || value == false
      when :string then value.is_a?(String)
      else false
      end
    end

    def consistent_candidates(candidates, observations)
      candidates.select do |candidate|
        observations.all? do |observation|
          candidate.fetch("call").call(observation["input"]) == observation["output"]
        end
      end
    end

    def find_distinguishing_witness(survivors, witness_domain)
      witness_domain.each do |input|
        outputs = survivors.map { |candidate| [candidate, candidate.fetch("call").call(input)] }
        (0...(outputs.length - 1)).each do |i|
          ((i + 1)...outputs.length).each do |j|
            left_candidate, left_output = outputs[i]
            right_candidate, right_output = outputs[j]
            next if left_output == right_output

            return {
              "input" => deep_dup(input),
              "candidate_ids" => [left_candidate["id"], right_candidate["id"]],
              "candidate_expressions" => [left_candidate["expression"], right_candidate["expression"]],
              "candidate_outputs" => [left_output, right_output]
            }
          end
        end
      end
      nil
    end

    def run_oracle(oracle, config, input)
      started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      out, err, status = Open3.capture3(
        RbConfig.ruby, "-e", ORACLE_RUNNER,
        oracle.fetch("file"), oracle.fetch("class"), oracle.fetch("method"),
        stdin_data: JSON.generate(input)
      )
      elapsed_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000).round
      parsed = begin
        out.empty? ? nil : JSON.parse(out)
      rescue JSON::ParserError
        nil
      end
      base = {
        "status" => "oracle_error",
        "mechanism" => "isolated_subprocess",
        "executable" => RbConfig.ruby,
        "parent_pid" => Process.pid,
        "exit_status" => status.exitstatus,
        "stdout_sha256" => Digest::SHA256.hexdigest(out),
        "stderr" => err[0, 500],
        "duration_ms" => elapsed_ms
      }
      unless status.success? && parsed.is_a?(Hash) && parsed["status"] == "observed"
        if parsed.is_a?(Hash)
          base["error_class"] = parsed["class"]
          base["error_message"] = parsed["message"]
          base["child_pid"] = parsed["pid"]
          base["child_ruby_version"] = parsed["ruby_version"]
          base["isolated"] = parsed["pid"].is_a?(Integer) && parsed["pid"] != Process.pid
        end
        return base
      end

      value = parsed["result"]
      unless valid_output_kind?(config, value)
        base["status"] = "unsupported_output"
        base["output_class"] = value.class.name
        base["child_pid"] = parsed["pid"]
        base["child_ruby_version"] = parsed["ruby_version"]
        base["isolated"] = parsed["pid"].is_a?(Integer) && parsed["pid"] != Process.pid
        return base
      end

      base.merge(
        "status" => "observed",
        "result" => value,
        "child_pid" => parsed["pid"],
        "child_ruby_version" => parsed["ruby_version"],
        "isolated" => parsed["pid"].is_a?(Integer) && parsed["pid"] != Process.pid
      )
    rescue SystemCallError => error
      {
        "status" => "oracle_error",
        "mechanism" => "isolated_subprocess",
        "error_class" => error.class.name,
        "error_message" => error.message,
        "parent_pid" => Process.pid,
        "isolated" => false
      }
    end

    def build_certificate(config, candidates, observations, survivor_ids, witness_history)
      input_kind = config.fetch("input_kind")
      output_kind = config.fetch("output_kind")
      input_type = config.fetch("input_type")
      output_type = config.fetch("output_type")
      lines = ["import Std", "", "namespace CapCandidateGenCertificate", ""]

      candidates.each_with_index do |candidate, index|
        lines << "def h#{index} : #{input_type} -> #{output_type} := #{candidate.fetch("lean")}"
      end
      lines << ""

      if observations.empty?
        lines << "def obs : List (Prod (#{input_type}) #{output_type}) := []"
      else
        entries = observations.map do |observation|
          "(#{lean_literal_for(observation["input"], input_kind)}, " \
            "#{lean_literal_for(observation["output"], output_kind)})"
        end
        lines << "def obs : List (Prod (#{input_type}) #{output_type}) := ["
        lines << "  #{entries.join(",\n  ")}"
        lines << "]"
      end
      lines << ""

      candidates.each_with_index do |candidate, index|
        expression = "obs.all (fun p => decide (h#{index} p.1 = p.2))"
        if survivor_ids.include?(candidate["id"])
          lines << "theorem candidate_#{index}_consistent : #{expression} = true := by decide"
        else
          lines << "theorem candidate_#{index}_rejected : #{expression} = false := by decide"
        end
      end
      lines << ""

      witness_history.each_with_index do |witness, witness_index|
        left_id, right_id = witness.fetch("candidate_ids")
        left_index = candidates.index { |candidate| candidate["id"] == left_id }
        right_index = candidates.index { |candidate| candidate["id"] == right_id }
        input_text = lean_literal_for(witness.fetch("input"), input_kind)
        left_expression = "h#{left_index} #{input_text}"
        right_expression = "h#{right_index} #{input_text}"
        number = witness_index + 1
        lines << "theorem witness_distinguishes_#{number} : " \
                 "(#{left_expression} != #{right_expression}) = true := by decide"
        lines << "theorem witness_output_left_#{number} : #{left_expression} = " \
                 "#{lean_literal_for(witness.fetch("candidate_outputs")[0], output_kind)} := by decide"
        lines << "theorem witness_output_right_#{number} : #{right_expression} = " \
                 "#{lean_literal_for(witness.fetch("candidate_outputs")[1], output_kind)} := by decide"
      end

      if survivor_ids.empty? && !candidates.empty?
        conjunction = candidates.each_index.map do |index|
          "(obs.all (fun p => decide (h#{index} p.1 = p.2)) = false)"
        end.join(" /\\ ")
        lines << "theorem version_space_empty : #{conjunction} := by decide"
      end

      if survivor_ids.length == 1 && witness_history.empty?
        index = candidates.index { |candidate| candidate["id"] == survivor_ids.first }
        lines << "theorem unique_survivor_consistent : " \
                 "obs.all (fun p => decide (h#{index} p.1 = p.2)) = true := by decide"
      end

      lines << ""
      lines << "end CapCandidateGenCertificate"
      lines << ""
      lines.join("\n")
    end

    def lean_literal_for(value, kind)
      case kind
      when :int
        integer = Integer(value)
        integer.negative? ? "(#{integer})" : integer.to_s
      when :bool
        value ? "true" : "false"
      when :string
        JSON.generate(value.to_s)
      when :int_pair
        "(#{lean_literal_for(value[0], :int)}, #{lean_literal_for(value[1], :int)})"
      when :bool_pair
        "(#{lean_literal_for(value[0], :bool)}, #{lean_literal_for(value[1], :bool)})"
      else
        raise ArgumentError, "unsupported Lean literal kind: #{kind.inspect}"
      end
    end

    def deep_dup(value)
      JSON.parse(JSON.generate(value))
    end
  end
end
