# frozen_string_literal: true

require "json"
require "digest"
require_relative "adapter_sdk"
require_relative "adapters"
require_relative "native_batch"
require_relative "canonical"

module ML50
  module Conformance
    module_function

    def same_success?(left, right)
      [left, right].all? { |out| out["status"] == "ok" && out.key?("value") } &&
        left["value"].eql?(right["value"])
    end

    def cartesian_domain(domains)
      keys = domains.keys
      return [] if keys.empty? || domains.values.any?(&:empty?)
      arrays = keys.map { |k| domains[k] }
      arrays.first.product(*arrays[1..]).map { |combo| keys.zip(combo).to_h }
    end

    # Generate fresh input pairs, including negative operands. The range keeps
    # multiplication within signed 32 bits on every registered integer target.
    def corpus(domains, seed, trials)
      raise ArgumentError, "at least 100 trials required" unless trials.is_a?(Integer) && trials >= 100
      raise ArgumentError, "seed must be an integer" unless seed.is_a?(Integer)
      base = cartesian_domain(domains)
      raise ArgumentError, "domain must not be empty" if base.empty?
      unless domains.keys.sort == %w[qty unit] && domains.values.flatten.all? { |v| v.is_a?(Integer) && v.abs <= 32_767 }
        raise ArgumentError, "expected bounded integer parameters unit and qty"
      end
      edges = cartesian_domain("unit" => [100, 99, 101, -1, 0], "qty" => [50, 49, 51, -1, 0])
      boundary = base | edges
      rng = Random.new(seed)
      generated = Array.new(trials) do
        { "unit" => rng.rand(-128..128), "qty" => rng.rand(-64..64) }
      end
      [boundary, generated]
    end

    def prepare(lang, expr, types, mutant_expr)
      profile = Adapters.profile_for(lang)
      packet = Adapters.parse_to_ir(lang, expr, types: types)
      emitted = Adapters.emit_from_ir(lang, packet)
      reparsed = Adapters.parse_to_ir(lang, emitted, types: types)
      mutant = Adapters.parse_to_ir(lang, mutant_expr, types: types)
      operator = Adapters.emit_from_ir(lang, mutant)
      unless operator == emitted.sub("*", "+") || operator == emitted
        raise ArgumentError, "operator mutation must replace multiplication by addition"
      end
      branch = emitted.include?("<=") ? emitted.sub("<=", "<") : emitted.sub("-le", "-lt")
      { profile: profile, packet: packet, ir: packet.fetch("ir"), round_trip: reparsed.fetch("ir"),
        expressions: [expr, emitted, operator, branch] }
    end

    def evaluate(spec, env, values)
      model = AdapterSDK.eval_ir(spec[:ir], env, profile_id: spec[:profile])
      rt = AdapterSDK.eval_ir(spec[:round_trip], env, profile_id: spec[:profile])
      original, emitted, operator, branch = values
      correct = same_success?(model, rt) && model["value"].eql?(original) && original.eql?(emitted)
      { "env" => env, "model" => model, "round_trip" => rt, "original" => original, "emitted" => emitted,
        "operator" => operator, "branch" => branch, "correct" => correct }
    end

    def witnessed?(row, kind)
      return !row.fetch("correct") if kind == "mismatch"

      row.fetch("correct") && !row.fetch(kind).eql?(row.fetch("emitted"))
    end

    def smaller_inputs(env)
      candidates = env.to_h do |key, n|
        threshold = key == "unit" ? 100 : 50
        values = [0, 1, -1, n / 2, threshold - 1, threshold, threshold + 1, n]
        [key, values.uniq.select { |v| v == n || v.abs < n.abs }]
      end
      cartesian_domain(candidates).sort_by { |item| item.values.sum(&:abs) }
    end

    def run_rows(lang, spec, inputs, log)
      native = NativeBatch.run(lang, spec[:expressions], inputs)
      values = native.delete("values")
      log << native.merge("inputs_sha256" => Digest::SHA256.hexdigest(JSON.generate(inputs)), "count" => inputs.length)
      return [] unless native["status"] == "ok" && values.is_a?(Array) && values.length == inputs.length

      inputs.zip(values).map { |env, tuple| evaluate(spec, env, tuple) }
    end

    def witness_digest(lang, spec, kind, row)
      Canonical.sha256([lang, spec[:profile], spec[:packet].fetch("sha256"), spec[:expressions], kind, row])
    end

    def reproduce(lang, spec, kind, env, log, expected_digest: nil)
      row = run_rows(lang, spec, [env], log).first
      digest = witness_digest(lang, spec, kind, row) if row
      expected_digest ||= digest
      command = "ruby tools/ml50_conformance.rb replay #{lang} #{kind} #{env.fetch('unit')} #{env.fetch('qty')}"
      { "reproduced" => !!(row && witnessed?(row, kind) && digest == expected_digest),
        "input" => env, "observation" => row, "witness_sha256" => digest,
        "expected_sha256" => expected_digest, "command" => [command, expected_digest].compact.join(" ") }
    end

    def replay(lang, kind, unit, qty, expr:, types:, mutant_expr:, domains:, expected_digest: nil)
      raise ArgumentError, "unknown replay kind" unless %w[operator branch mismatch].include?(kind)
      raise ArgumentError, "out of range" unless [unit, qty].all? { |n| n.is_a?(Integer) && n.abs <= 32_767 }
      spec = prepare(lang, expr, types, mutant_expr)
      log = []
      if expected_digest && !/\A[0-9a-f]{64}\z/.match?(expected_digest)
        raise ArgumentError, "invalid witness digest"
      end
      reproduce(lang, spec, kind, { "unit" => unit, "qty" => qty }, log,
                expected_digest: expected_digest).merge("runs" => log)
    end

    def verify_language(language_id, expr:, types:, domains:, mutant_expr:, seed: 20261213, pbt_trials: 100)
      lang = language_id.to_s
      boundary, generated = corpus(domains, seed, pbt_trials)
      spec = prepare(lang, expr, types, mutant_expr)
      log = []
      rows = run_rows(lang, spec, boundary + generated, log)
      complete = rows.length == boundary.length + generated.length
      mismatches = rows.reject { |row| row["correct"] }
      trials = rows.drop(boundary.length)
      witnesses = {}
      %w[operator branch mismatch].each do |kind|
        first = rows.find { |row| witnessed?(row, kind) }
        next unless first

        candidates = smaller_inputs(first["env"])
        small = run_rows(lang, spec, candidates, log).find { |row| witnessed?(row, kind) }
        next unless small

        expected = witness_digest(lang, spec, kind, small)
        witnesses[kind] = reproduce(lang, spec, kind, small["env"], log, expected_digest: expected)
                          .merge("original_input" => first["env"], "shrunk_observation" => small)
      end
      killed = %w[operator branch].all? { |kind| witnesses.dig(kind, "reproduced") }
      failed = log.find { |run| run["status"] != "ok" }
      differential = complete ? (mismatches.empty? ? "passed" : "failed") : log.first["status"]
      differential = "failed" if differential == "ok"
      overall = if failed
                  { "unavailable" => "partial_runtime_unavailable", "timeout" => "timeout" }.fetch(failed["status"], "failed")
                elsif complete && mismatches.empty? && killed
                  "passed"
                else
                  "failed"
                end
      {
        "language" => lang, "profile_id" => spec[:profile], "ir_sha256" => spec[:packet].fetch("sha256"),
        "lean_theorems" => [], "runs" => log, "expressions" => %w[original emitted operator branch].zip(spec[:expressions]).to_h,
        "differential" => { "status" => differential, "checked_rows" => [rows.length, boundary.length].min,
                            "domain_rows" => boundary.length, "mismatches" => mismatches, "reason" => failed&.fetch("reason", nil) },
        "pbt" => { "seed" => seed, "trials" => trials.length, "valid_passed" => trials.count { |row| row["correct"] },
                   "status" => complete ? (trials.all? { |row| row["correct"] } ? "passed" : "failed") : "not_run" },
        "mutation" => { "killed" => killed, "status" => complete ? (killed ? "killed" : "survived") : "not_run" },
        "counterexamples" => witnesses,
        "round_trip" => { "supported" => true, "emitted" => spec[:expressions][1], "status" => differential },
        "status" => overall
      }
    end
  end
end
