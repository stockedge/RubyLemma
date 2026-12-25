# frozen_string_literal: true

require "base64"
require "json"
require "open3"
require "uri"
require_relative "../lib/rails_formal/gap_47_leak_free_evaluator"

data_dir = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)
registry = JSON.parse(File.read(File.join(data_dir, "registry.json"), encoding: "utf-8"))
compare_input = JSON.parse(File.read(File.join(data_dir, "compare_input.json"), encoding: "utf-8"))
holdout_split = JSON.parse(File.read(File.join(data_dir, "holdout_split_v1.json"), encoding: "utf-8"))
audit_v2 = JSON.parse(File.read(File.join(data_dir, "independent_audit_v2.json"), encoding: "utf-8"))

repo_by_app = registry.fetch("apps").to_h { |a| [a.fetch("id"), a.fetch("name")] }
targets = compare_input.fetch("targets")

# Pre-fetch all 120 real OSS files in parallel using ONLY sanitized fields (app_id, file_path, commit).
cache = {}
mu = Mutex.new
queue = Queue.new
targets.each { |t| queue << [t.fetch("id"), t.fetch("app_id"), t.fetch("file_path"), t.fetch("commit")] }

8.times.map do
  Thread.new do
    loop do
      item = begin; queue.pop(true); rescue ThreadError; break; end
      tid, app_id, file_path, commit = item
      repo = repo_by_app.fetch(app_id)
      enc = file_path.split("/").map { |s| URI.encode_www_form_component(s) }.join("/")
      out, _err, st = Open3.capture3("gh", "api", "repos/#{repo}/contents/#{enc}?ref=#{commit}")
      src = nil
      if st.success?
        j = JSON.parse(out)
        src = Base64.decode64(j["content"]).force_encoding("UTF-8") if j["encoding"] == "base64" && j["content"].is_a?(String)
      end
      mu.synchronize { cache[tid] = src }
    end
  end
end.each(&:join)

eval_report = RailsFormal::Gap47LeakFreeEvaluator.evaluate(
  targets: targets,
  holdout_split: holdout_split,
  max_lines: 10_000,
  source_loader: ->(sanitized) { cache[sanitized.fetch("target_id")] }
)

comparative = RailsFormal::Gap47LeakFreeEvaluator.build_comparative_benchmark(
  leak_free_eval: eval_report,
  audit_v2_doc: audit_v2,
  legacy_compare_doc: compare_input
)

eval_path = File.join(data_dir, "leak_free_prism_eval_v1.json")
cmp_path = File.join(data_dir, "comparative_benchmark_v1.json")
File.write(eval_path, JSON.pretty_generate(eval_report) + "\n", encoding: "utf-8")
File.write(cmp_path, JSON.pretty_generate(comparative) + "\n", encoding: "utf-8")

all_s = eval_report.dig("strata", "all")
ho_s = eval_report.dig("strata", "holdout")
puts "AUDIT=#{eval_report.dig('input_generation_audit', 'status')} SAFE=#{eval_report.dig('input_generation_audit', 'safe_confirmed')} SHA_MATCHED=#{eval_report['sha256_verified_count']}/#{eval_report['total_targets']}"
puts "ALL_120: #{all_s['counts']} PREC=#{all_s['precision']} REC=#{all_s['recall_decided']} FPR=#{all_s['control_fpr_decided']} BAL_ACC=#{all_s['balanced_accuracy']}"
puts "HOLDOUT_30: #{ho_s['counts']} PREC=#{ho_s['precision']} REC=#{ho_s['recall_decided']} FPR=#{ho_s['control_fpr_decided']} BAL_ACC=#{ho_s['balanced_accuracy']}"
puts "UNKNOWN_HOLDOUT_CANDIDATES=#{eval_report['unknown_holdout_candidates'].map { |c| "#{c['target_id']}(#{c['check_ids'].join(',')})" }.join(' | ')}"
