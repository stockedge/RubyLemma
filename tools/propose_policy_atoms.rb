#!/usr/bin/env ruby
# frozen_string_literal: true

# 事実表（policy_observations_to_quint.rb facts の出力）の変数から、LLM に業務上の原子命題の候補を提案させ、機械で検証する。
# 式の合成はしない（採用した原子は compare_atom_synthesis 系の呼び出し側が PolicyExpressionAtomSynthesis に渡す）。
# LLM に送るのは変数名・型・階層と識別子でない列の観測値の種類だけで、観測行・判定結果・ポリシー名は送らない。
# 出力に LLM の生の応答（raw_output）も残すので、再集計では LLM を呼び直さない。
# モデルは環境変数 GEMINI_MODEL / GEMINI_THINKING_LEVEL / GEMINI_MAX_OUTPUT_TOKENS で決まる。
require "json"
require "optparse"
require_relative "../lib/rails_formal/gemini_hypothesis_provider"
require_relative "../lib/rails_formal/policy_expression_atom_proposer"

module ProposePolicyAtoms
  module_function

  def run(argv)
    options = { location: "global" }
    OptionParser.new do |parser|
      parser.on("--facts PATH") { |value| options[:facts] = value }
      parser.on("--project ID") { |value| options[:project] = value }
      parser.on("--location LOCATION") { |value| options[:location] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--read-timeout SECONDS", Integer, "応答待ちの上限。思考の長いモデルは既定の 90 秒を超えて失敗しうる") { |value| options[:read_timeout] = value }
      parser.on("--print-request", "LLM へ送る内容だけを表示して終了する（呼び出しなし）") { options[:print_request] = true }
    end.parse!(argv)
    facts = JSON.parse(File.read(options.fetch(:facts)))
    if options[:print_request]
      puts JSON.pretty_generate(RailsFormal::PolicyExpressionAtomProposer.build_request(facts))
      return 0
    end

    provider = RailsFormal::GeminiHypothesisProvider.new(project: options.fetch(:project), location: options.fetch(:location), **options.slice(:read_timeout))
    verdict = RailsFormal::PolicyExpressionAtomProposer.propose(facts, provider:)
    result = { "policy" => facts.fetch("policy"), "predicate" => facts.fetch("predicate") }.merge(verdict)
    text = JSON.pretty_generate(result)
    options[:output] ? File.write(options.fetch(:output), text) : puts(text)
    0
  rescue ArgumentError, KeyError, OptionParser::ParseError => error
    warn "propose_policy_atoms: #{error.message}"
    2
  end
end

exit ProposePolicyAtoms.run(ARGV) if $PROGRAM_NAME == __FILE__
