#!/usr/bin/env ruby
# frozen_string_literal: true

# 介入実験の実行結果を分析する。述語ごとに「結果を反転させたノブ」を求め、合成式が読む条件と突き合わせる。
#
#   analyze_policy_interventions.rb --catalog knob_catalog.json --facts-dir facts/ --plan plan.json --execution execution.json \
#     --tiered-json tiered_synthesis.json --expression-dir mechanical=results/mechanical/ --output report.json --markdown report.md
#
# 式の与え方（複数可）:
#   --tiered-json PATH       [{"file": "Policy__predicate", "plain": 式, "tiered": 式}, ...] 。"plain" と "tiered" の 2 種類として扱う。
#   --expression-dir KIND=DIR  DIR/*.json の "policy" / "predicate" / "accepted_expression" を KIND の式として扱う。
# --observations PATH を付けると、介入を rspec_policy_observer.rb 付きで実行して得た観測から、介入後の状態で式が読む変数の
# 実測値を取り出し、射影の仮定なしで「式が介入後の結果を当てるか」も調べる。
require "json"
require "optparse"
require "tmpdir"
require_relative "../lib/rails_formal/policy_intervention_analysis"
require_relative "../lib/rails_formal/policy_intervention_observations"
require_relative "policy_observations_to_quint"

module AnalyzePolicyInterventions
  class Error < StandardError; end

  module_function

  def load_facts_directory(directory)
    Dir.glob(File.join(directory, "*.json")).sort.to_h do |path|
      facts = JSON.parse(File.read(path))
      ["#{facts.fetch('policy')}##{facts.fetch('predicate')}", facts]
    end
  end

  # "Policy__predicate" → "Policy#predicate?"
  def predicate_key_from_file_name(name)
    policy, predicate = name.split("__", 2)
    raise Error, "cannot read a predicate from #{name.inspect}" unless policy && predicate

    "#{policy}##{predicate}?"
  end

  def load_tiered_json(path)
    entries = JSON.parse(File.read(path))
    %w[plain tiered].to_h do |kind|
      [kind, entries.to_h { |entry| [predicate_key_from_file_name(entry.fetch("file")), entry.fetch(kind)] }]
    end
  end

  def load_expression_directory(directory)
    Dir.glob(File.join(directory, "*.json")).sort.each_with_object({}) do |path, expressions|
      next if File.basename(path) == "summary.json" # 実験全体の集計で、述語ごとの式ではない

      entry = JSON.parse(File.read(path))
      expressions["#{entry.fetch('policy')}##{entry.fetch('predicate')}"] = entry.fetch("accepted_expression")
    end
  end

  # 事実表の oracle 変数（TenantUser / User の述語値）は、合成の入力と同じく使わない（facts_v6 と同じ --oracle-min-depth 99）。
  def load_measured_rows(observations_path, execution)
    Dir.mktmpdir("intervention_observations") do |directory|
      builder = ->(path, policy:, predicate:) { PolicyObservationsToQuint.build_facts(path, policy:, predicate:, oracle_min_depth: 99) }
      RailsFormal::PolicyInterventionObservations.measured_rows(observations_path:, execution:, work_directory: directory, facts_builder: builder)
    end
  end

  def render_markdown(report)
    summary = report.fetch("summary")
    lines = ["# 介入実験の分析", "", "- 述語数: #{summary['predicate_count']}（実行できた: #{summary['executed_count']}）"]
    summary.fetch("unexecutable").each { |predicate_key, reason| lines << "- 実行できない述語 #{predicate_key}: #{reason}" }
    lines << "- 結果に効くノブが 1 つも無かった述語: #{summary['predicates_without_causal_knob'].join(', ').then { _1.empty? ? 'なし' : _1 }}"
    summary.fetch("by_expression_kind").each do |kind, kind_summary|
      lines += ["", "## 式の種類: #{kind}", "",
                "- 比較した述語: #{kind_summary['compared_count']}、介入の結果と一致: #{kind_summary['agree'].length}、不一致: #{kind_summary['disagree'].length}",
                "- 条件（原子命題）の分類: #{kind_summary['atom_classification_counts'].map { |name, count| "#{name}=#{count}" }.join(', ')}",
                "- うち、式の変数が全部ノブの射影に載っているのに不一致: #{kind_summary['disagree_with_only_projected_variables'].length}",
                "- 判定の内訳: #{kind_summary['verdict_counts'].map { |name, count| "#{name}=#{count}" }.join(', ')}",
                "- 実測の変数で介入後の結果も当てた式: #{kind_summary['measured_all_correct'].length}、外した式: #{kind_summary['measured_mismatching'].length}",
                "- 事実行そのものを説明できない式（base_misfit）: #{kind_summary['base_misfit'].length}"]
      lines += ["", "| 述語 | 判定 | 効いたノブ | 式が読むノブ | 効いたが式に無いノブ | 射影での予測外れ（式が余計 / 式が見落とし） | 実測での不一致（不一致/全状態） | 射影できない変数 | 代理・偶然の疑い（条件の分類） |", "| --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
      report.fetch("predicates").each do |predicate_key, predicate_report|
        next unless predicate_report["status"] == "executed" && predicate_report.fetch("expressions").key?(kind)

        comparison = predicate_report.fetch("expressions").fetch(kind)
        doubtful = comparison.fetch("atoms").reject { _1["classification"] == "supported" }.map { "#{_1['atom']} [#{_1['classification']}/#{_1['tier']}]" }
        measured = comparison["measured"]
        lines << "| #{predicate_key} | #{comparison['verdict']} | #{predicate_report['causal_knobs'].join(', ')} | #{comparison['used_knobs'].join(', ')} | #{comparison['causal_but_unused_knobs'].join(', ')} | #{comparison['spurious_knobs'].join(', ')} / #{comparison['missed_knobs'].join(', ')} | " \
                 "#{measured ? "#{measured['mismatches']}/#{measured['cases']}" : '-'} | #{comparison['unprojected_variables'].join(', ')} | #{doubtful.join('; ')} |"
      end
    end
    lines.join("\n") << "\n"
  end

  def run(argv)
    options = { expression_dirs: {} }
    OptionParser.new do |parser|
      parser.on("--catalog PATH") { |value| options[:catalog] = value }
      parser.on("--facts-dir PATH") { |value| options[:facts_dir] = value }
      parser.on("--plan PATH") { |value| options[:plan] = value }
      parser.on("--execution PATH") { |value| options[:execution] = value }
      parser.on("--tiered-json PATH") { |value| options[:tiered_json] = value }
      parser.on("--expression-dir KIND=DIR") { |value| kind, directory = value.split("=", 2); options[:expression_dirs][kind] = directory }
      parser.on("--observations PATH") { |value| options[:observations] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--markdown PATH") { |value| options[:markdown] = value }
    end.parse!(argv)
    expressions_by_kind = {}
    expressions_by_kind.merge!(load_tiered_json(options[:tiered_json])) if options[:tiered_json]
    options[:expression_dirs].each { |kind, directory| expressions_by_kind[kind] = load_expression_directory(directory) }
    raise Error, "no expressions given (--tiered-json / --expression-dir)" if expressions_by_kind.empty?

    execution = JSON.parse(File.read(options.fetch(:execution)))
    measured_rows = options[:observations] && load_measured_rows(options[:observations], execution)
    report = RailsFormal::PolicyInterventionAnalysis.analyze(
      plan: JSON.parse(File.read(options.fetch(:plan))), execution:,
      catalog: RailsFormal::PolicyInterventionCatalog.load(options.fetch(:catalog)),
      facts_by_predicate: load_facts_directory(options.fetch(:facts_dir)), expressions_by_kind:, measured_rows:
    )
    File.write(options.fetch(:output), JSON.pretty_generate(report))
    File.write(options[:markdown], render_markdown(report)) if options[:markdown]
    report.fetch("summary").fetch("by_expression_kind").each do |kind, kind_summary|
      puts "#{kind}: compared=#{kind_summary['compared_count']} agree=#{kind_summary['agree'].length} disagree=#{kind_summary['disagree'].length} atoms=#{kind_summary['atom_classification_counts']}"
    end
    0
  rescue Error, ArgumentError, KeyError, OptionParser::ParseError, RailsFormal::PolicyInterventionAnalysis::Error, RailsFormal::PolicyInterventionObservations::Error, PolicyObservationsToQuint::Error, RailsFormal::PolicyInterventionCatalog::Error, RailsFormal::PolicyExpression::UnsupportedSyntax => error
    warn "analyze_policy_interventions: #{error.message}"
    2
  end
end

exit AnalyzePolicyInterventions.run(ARGV) if $PROGRAM_NAME == __FILE__
