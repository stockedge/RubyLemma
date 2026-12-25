# frozen_string_literal: true

require_relative "../lib/rails_formal/holdout_auto_discovery_repro"

repo_root = File.expand_path("..", __dir__)
ev = RailsFormal::HoldoutAutoDiscoveryRepro.run(repo_root: repo_root, write_evidence: true)
puts "CLASSIFICATION=#{ev['classification']} UNKNOWN_AUTO_DISCOVERY=#{ev['counted_as_unknown_auto_discovery']} STATIC_MATCHES=#{ev.dig('autonomous_static_discovery', 'match_count')} MIN_CE=#{ev.dig('counterexample_search', 'minimal_counterexample', 'minimized_input').inspect} REG_FAILS_ON_UPSTREAM=#{ev.dig('generated_regression_run_on_upstream_source', 'reproduces_failure_in_separate_process')}"
exit(ev["classification"] == "ConfirmedDefect" ? 0 : 1)
