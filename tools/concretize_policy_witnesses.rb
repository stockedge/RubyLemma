#!/usr/bin/env ruby
# frozen_string_literal: true

# z3 の witness（候補式が食い違う入力）を実アプリの状態として具体化し、実行結果で候補式を反証できたか記録する。
#
#   plan              pairs（status=distinguishable）→ 試行計画。witness → 状態ノブの対応規則（--rules）は対象アプリ側が持つ。
#   judge             試行計画 + 実アプリでの観測（rspec_policy_observer.rb の JSONL）+ 試行ログ → ペアごとの結論 JSON。
#   verify-roundtrip  プール観測を事実表の行へ再構成し、事実表と一致するか確認する（再構成器の前提検査）。
#
# 実際の状態構築と policy 実行は対象アプリ側の spec（試行計画の knobs を読む）が行う。
require "json"
require "optparse"
require "set"
require_relative "../lib/rails_formal/policy_witness_concretizer"

module ConcretizePolicyWitnesses
  class Error < StandardError; end

  PWC = RailsFormal::PolicyWitnessConcretizer
  ATTEMPT_ID_PATTERN = /\battempt=(?<attempt_id>[\w.-]+)/

  module_function

  def facts_path(facts_directory, pair)
    File.join(facts_directory, "#{pair.fetch('policy')}__#{pair.fetch('predicate').delete('?')}.json")
  end

  def load_json(path) = JSON.parse(File.read(path))

  def distinguishable_pairs(pairs_path)
    load_json(pairs_path).each_with_index.select { |pair, _| pair.fetch("status") == "distinguishable" }
  end

  # rules_path は WitnessStateRules.plan(pair) を定義する Ruby ファイル。
  # 戻り値: { "notes" => [{ "severity" => "info"|"blocking", "message" => ... }], "attempts" => [{ "knobs" => {...} }, ...] }
  def plan(pairs_path:, rules_path:)
    load File.expand_path(rules_path)
    distinguishable_pairs(pairs_path).map do |pair, pair_index|
      planned = WitnessStateRules.plan(pair)
      attempts = planned.fetch("attempts").each_with_index.map do |attempt, attempt_index|
        { "attempt_id" => format("p%02d-a%d", pair_index, attempt_index + 1), "policy" => pair.fetch("policy"), "predicate" => pair.fetch("predicate"),
          "knobs" => attempt.fetch("knobs"), "why" => attempt.fetch("why") }
      end
      { "pair_index" => pair_index, "policy" => pair.fetch("policy"), "predicate" => pair.fetch("predicate"), "pair" => pair.fetch("pair"),
        "notes" => planned.fetch("notes"), "attempts" => attempts }
    end
  end

  def read_jsonl(path)
    File.foreach(path).map { JSON.parse(_1) }
  end

  # attempt_id → 観測レコード（例外の無い例だけが観測を持つ）。同じ試行の観測が複数あれば、状態が混ざっているので止める。
  def observations_by_attempt(observations_path)
    read_jsonl(observations_path).each_with_object({}) do |record, by_attempt|
      match = ATTEMPT_ID_PATTERN.match(record.fetch("example").fetch("description"))
      next unless match

      attempt_id = match[:attempt_id]
      raise Error, "attempt #{attempt_id} was observed more than once" if by_attempt.key?(attempt_id)

      by_attempt[attempt_id] = record
    end
  end

  def attempt_log_by_id(attempt_log_path)
    read_jsonl(attempt_log_path).each_with_object({}) do |entry, by_id|
      raise Error, "attempt #{entry['attempt_id']} was logged more than once" if by_id.key?(entry.fetch("attempt_id"))

      by_id[entry.fetch("attempt_id")] = entry
    end
  end

  def judge_attempt(pair, attempt, observation_record, log_entry, facts)
    attempt_id = attempt.fetch("attempt_id")
    base = { "attempt_id" => attempt_id, "knobs" => attempt.fetch("knobs"), "why" => attempt.fetch("why") }
    raise Error, "attempt #{attempt_id} has no log entry (the spec did not run it)" if log_entry.nil?

    base["constructed_state"] = log_entry["constructed_state"]
    return base.merge("outcome" => "unresolved", "reason" => "#{log_entry.fetch('phase')} failed: #{log_entry.fetch('error')}") if log_entry["error"]

    raise Error, "attempt #{attempt_id} was logged as built but has no observation" if observation_record.nil?
    raise Error, "attempt #{attempt_id} example failed after observation" unless observation_record.dig("example", "status") == "passed"

    observations = observation_record.fetch("observations").select { _1.fetch("policy") == pair.fetch("policy") && _1.fetch("predicate") == pair.fetch("predicate") }
    raise Error, "attempt #{attempt_id}: expected exactly one observation of the target predicate, got #{observations.length}" unless observations.length == 1

    base.merge("outcome" => "observed", "judgement" => PWC.judge_attempt(pair, observations.first, facts))
  end

  def judge(pairs_path:, plan_path:, observations_path:, attempt_log_path:, facts_directory:)
    pairs = load_json(pairs_path)
    observation_by_attempt = observations_by_attempt(observations_path)
    log_by_attempt = attempt_log_by_id(attempt_log_path)
    plan = load_json(plan_path)
    known_attempt_ids = plan.flat_map { |planned| planned.fetch("attempts").map { _1.fetch("attempt_id") } }.to_set
    stray = (observation_by_attempt.keys + log_by_attempt.keys).uniq.reject { known_attempt_ids.include?(_1) }
    raise Error, "observations or logs for unknown attempts: #{stray.first(5).inspect}" unless stray.empty?

    plan.map do |planned|
      pair = pairs.fetch(planned.fetch("pair_index"))
      raise Error, "plan for pair #{planned['pair_index']} does not match the pairs file" unless pair.values_at("policy", "predicate", "pair") == planned.values_at("policy", "predicate", "pair")

      facts = load_json(facts_path(facts_directory, pair))
      attempts = planned.fetch("attempts").map do |attempt|
        judge_attempt(pair, attempt, observation_by_attempt[attempt.fetch("attempt_id")], log_by_attempt[attempt.fetch("attempt_id")], facts)
      end
      PWC.conclude(pair, planning_notes: planned.fetch("notes"), attempts:).merge("pair_index" => planned.fetch("pair_index"))
    end
  end

  # プール観測の全件を事実表の行へ再構成し、事実表の行集合と一致するか確認する。
  # 一致しなければ、再構成器が事実表の作り方（変数の絞り込み・正規化）を再現できていない。
  def verify_roundtrip(pool_path:, facts_directory:, pairs_path:)
    keys = load_json(pairs_path).map { [_1.fetch("policy"), _1.fetch("predicate")] }.uniq
    keys.map do |policy, predicate|
      facts = load_json(facts_path(facts_directory, { "policy" => policy, "predicate" => predicate }))
      expected = facts.fetch("rows").to_set { [_1.fetch("values"), _1.fetch("result")] }
      rebuilt = PolicyObservationsToQuint.load_observations(pool_path, policy:, predicate:).to_set do |entry|
        observation = entry.fetch("observation")
        [PWC.observed_row_values(observation, facts), observation.fetch("result")]
      end
      { "policy" => policy, "predicate" => predicate, "fact_rows" => expected.length, "rebuilt_rows" => rebuilt.length,
        "missing_from_rebuilt" => (expected - rebuilt).length, "unexpected_in_rebuilt" => (rebuilt - expected).length }
    end
  end

  def run(argv)
    command = argv.shift
    options = {}
    OptionParser.new do |parser|
      parser.on("--pairs PATH") { options[:pairs] = _1 }
      parser.on("--rules PATH") { options[:rules] = _1 }
      parser.on("--plan PATH") { options[:plan] = _1 }
      parser.on("--observations PATH") { options[:observations] = _1 }
      parser.on("--attempt-log PATH") { options[:attempt_log] = _1 }
      parser.on("--facts-dir PATH") { options[:facts_dir] = _1 }
      parser.on("--pool PATH") { options[:pool] = _1 }
      parser.on("--output PATH") { options[:output] = _1 }
    end.parse!(argv)
    fetch = ->(key) { options.fetch(key) { raise Error, "--#{key.to_s.tr('_', '-')} is required for #{command}" } }
    result =
      case command
      when "plan" then plan(pairs_path: fetch.(:pairs), rules_path: fetch.(:rules))
      when "judge"
        judge(pairs_path: fetch.(:pairs), plan_path: fetch.(:plan), observations_path: fetch.(:observations),
              attempt_log_path: fetch.(:attempt_log), facts_directory: fetch.(:facts_dir))
      when "verify-roundtrip" then verify_roundtrip(pool_path: fetch.(:pool), facts_directory: fetch.(:facts_dir), pairs_path: fetch.(:pairs))
      else raise Error, "unknown command #{command.inspect} (plan | judge | verify-roundtrip)"
      end
    File.write(fetch.(:output), JSON.pretty_generate(result)) if options[:output]
    summarize(command, result)
    0
  rescue Error, PWC::Error, PolicyObservationsToQuint::Error, OptionParser::ParseError => error
    warn "error: #{error.message}"
    1
  end

  def summarize(command, result)
    case command
    when "plan" then puts "planned #{result.length} pairs, #{result.sum { _1.fetch('attempts').length }} attempts"
    when "judge"
      puts JSON.pretty_generate(PWC.summarize(result))
    when "verify-roundtrip"
      result.each { puts "#{_1['policy']}##{_1['predicate']}: fact_rows=#{_1['fact_rows']} rebuilt=#{_1['rebuilt_rows']} missing=#{_1['missing_from_rebuilt']} unexpected=#{_1['unexpected_in_rebuilt']}" }
    end
  end
end

exit ConcretizePolicyWitnesses.run(ARGV) if $PROGRAM_NAME == __FILE__
