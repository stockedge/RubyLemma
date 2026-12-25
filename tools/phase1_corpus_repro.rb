# frozen_string_literal: true

require_relative "../lib/rails_formal/phase1_corpus_repro"

repo_root = File.expand_path("..", __dir__)
ids = ARGV.empty? ? RailsFormal::Phase1CorpusRepro::CASE_IDS : ARGV
results = {}
mu = Mutex.new

threads = ids.map do |cid|
  Thread.new do
    ev = RailsFormal::Phase1CorpusRepro.run_case(case_id: cid, repo_root: repo_root, write_evidence: true)
    mu.synchronize { results[cid] = ev }
  end
end
threads.each(&:join)

failed = 0
ids.each do |cid|
  ev = results.fetch(cid)
  min_in = ev.dig("counterexample_search", "minimal_counterexample", "minimized_input")
  reg_ok = ev.dig("generated_regression_verification", "fails_before_and_passes_after")
  puts "CASE=#{cid} STATUS=#{ev['classification']} MIN_CE=#{min_in.inspect} REG_OK=#{reg_ok} CONDITIONS=#{ev['conditions'].inspect}"
  failed += 1 unless ev["classification"] == "ConfirmedDefect"
end

exit(failed.zero? ? 0 : 1)
