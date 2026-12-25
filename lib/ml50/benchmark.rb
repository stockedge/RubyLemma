# frozen_string_literal: true

require "json"
require_relative "decision_roundtrip"

module ML50
  module Benchmark
    module_function

    FIX = "test/fixtures/ml50/benchmark"
    ROOT = File.expand_path("../..", __dir__)
    PLAN = JSON.parse(File.read(File.join(ROOT, FIX, "plan.json")))
    HOLDOUT = JSON.parse(File.read(File.join(ROOT, FIX, "holdout.json")))
    FIELDS = DecisionRoundtrip::FIELDS
    STAGES = %w[ordinary pbt model proof holdout].freeze

    # Table-driven oracle for discovery. The held-out rows have their own
    # expected observations and never enter this function during scoring.
    def expected(role, amount)
      ceiling = { 1 => 250, 2 => 750 }[role]
      return [0, 0, 0, 0] unless ceiling && amount.between?(1, 750)
      fee = amount.div(10) + (amount >= 375 ? 3 : 5)
      amount > ceiling ? [1, fee, 0, 0] : [1, fee, 1, amount + fee]
    end

    def domains
      reserved = HOLDOUT.map { |r| r.take(2) }
      ordinary = PLAN.fetch("ordinary")
      raise "holdout overlap or duplicates" unless reserved.uniq.size == 16 && (reserved & ordinary).empty?
      pbt = PLAN.fetch("pbt")
      rng = Random.new(PLAN.fetch("seed"))
      pool = Range.new(*pbt.fetch("role")).to_a.product(Range.new(*pbt.fetch("amount")).to_a)
      generated = (pool - reserved - ordinary).sample(pbt.fetch("count"), random: rng)
      model = PLAN.fetch("model")
      bounded = model.fetch("roles").product(Range.new(*model.fetch("amount")).to_a) - reserved
      raise "empty or incomplete stage" if generated.size != pbt["count"] || bounded.empty? || ordinary.empty?
      { "ordinary" => ordinary, "pbt" => generated, "model" => bounded, "holdout" => reserved }
    end

    def variants(target)
      cases = PLAN.fetch("mutants").map do |name, field, from, to, role, amount|
        original = target.source.fetch(field)
        raise "mutation drift #{name}" unless original.scan(from).length == 1 && from != to
        text = original.sub(from, to)
        packet = target.parse(text)
        raise "unchanged mutation" if packet.fetch("ir") == target.packets[field].fetch("ir")
        { id: name, field: field, source: text, packet: packet, witness: [role, amount] }
      end
      raise "mutation denominator" unless cases.map { |c| c[:id] }.uniq.size == 12 &&
        cases.map { |c| c[:field] }.tally == (0..3).to_h { |i| [i, 3] }
      cases
    end

    def model_trace(packets, row)
      role, amount = row
      env = { "role" => role, "amount" => amount }
      packets.map do |packet|
        outcome = AdapterSDK.eval_ir(packet.fetch("ir"), env, profile_id: packet.fetch("profile_id"))
        raise "unknown model transition #{outcome}" unless outcome["status"] == "ok" && outcome["value"].is_a?(Integer)
        outcome.fetch("value")
      end
    end

    # One immutable input, four observable fields. A bit is set when a
    # field becomes visible. Every unresolved field may be published next.
    def explore(values, input)
      role, amount = input
      raise "invalid state" unless values.size == 4 && values.all?(Integer)
      authorized, fee, approved, net = values
      allow = [1, 2].include?(role) && (1..750).cover?(amount)
      tariff = amount / 10 + (amount < 375 ? 5 : 3)
      consent = allow && (role == 2 || amount <= 250)
      violations = []
      edges = 0
      reached = { 0 => [] }
      queue = [0]
      until queue.empty?
        mask = queue.shift
        path = reached.fetch(mask)
        bad = (mask[0] == 1 && authorized != (allow ? 1 : 0)) ||
              (mask[1] == 1 && fee != (allow ? tariff : 0)) ||
              (mask[2] == 1 && approved != (consent ? 1 : 0)) ||
              (mask[3] == 1 && net != (consent ? amount + tariff : 0)) ||
              (mask[0] + mask[2] == 2 && approved > authorized) ||
              (mask[1] + mask[2] + mask[3] == 3 && net != approved * (amount + fee))
        violations << path if bad
        4.times do |i|
          next if mask[i] == 1
          edges += 1
          after = mask | (1 << i)
          next if reached.key?(after)
          reached[after] = path + [FIELDS[i]]
          queue << after
        end
      end
      raise "incomplete state graph" unless reached.size == 16 && edges == 32
      { states: reached.size, edges: edges, violation: violations.first }
    end

    def model_alarms(values, variants, input, totals)
      control = values.take(4)
      graph = explore(control, input)
      totals[:states] += graph[:states]
      totals[:edges] += graph[:edges]
      alarms = {}
      if graph[:violation]
        alarms["control_#{graph[:violation].last}"] = [input, graph[:violation]]
        return alarms # Invalid control invalidates the entire measurement.
      end
      variants.each_with_index do |variant, i|
        changed = control.dup
        changed[variant[:field]] = values.fetch(i + 4)
        graph = explore(changed, input)
        totals[:states] += graph[:states]
        totals[:edges] += graph[:edges]
        alarms[variant[:id]] = [input, graph[:violation]] if graph[:violation]
      end
      alarms
    end

    def compare(values, expected, variants, input)
      raise "bad observation" unless values.size == FIELDS.size + variants.size && values.all?(Integer)
      alarms = {}
      FIELDS.each_with_index do |field, i|
        alarms["control_#{field}"] = input unless values[i] == expected.fetch(i)
      end
      variants.each_with_index do |mutant, i|
        alarms[mutant.fetch(:id)] = input unless values[i + FIELDS.size] == expected.fetch(mutant.fetch(:field))
      end
      alarms
    end

    def summarize(stages, ids)
      raise "missing or duplicate case" unless ids.size == 12 && ids.uniq.size == 12
      raise "missing stage" unless stages.keys == STAGES
      found = []
      STAGES.to_h do |stage|
        hits = stages.fetch(stage).keys
        false_positives = hits & FIELDS.map { |field| "control_#{field}" }
        raise "invalid alarm" unless (hits - ids - false_positives).empty?
        detected = hits & ids
        # Confirmatory stages never influence the discovery denominator.
        extra = detected - found
        found |= detected unless %w[proof holdout].include?(stage)
        [stage, { detected: detected.size, additional_over_discovery: extra.size,
                  false_positives: false_positives.size, controls: FIELDS.size,
                  missed: ids - detected, unknown: 0, evidence: stages.fetch(stage) }]
      end
    end
  end
end
