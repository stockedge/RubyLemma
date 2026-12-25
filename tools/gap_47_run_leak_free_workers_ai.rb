# frozen_string_literal: true

require "base64"
require "digest"
require "json"
require "net/http"
require "open3"
require "time"
require "uri"
require_relative "../lib/rails_formal/gap_47_independent_audit"
require_relative "../lib/rails_formal/gap_47_leak_free_input"
require_relative "../lib/rails_formal/verification_pipeline"

# Leak-free symmetric external AI evaluation runner for #47 (RF47.W5).
#
# Uses `Gap47LeakFreeInput.build_symmetric_inputs` exclusively (NEVER reads
# `changed_lines`, `fix_commit`, or `ground_truth`), verifies `safe_confirmed: true`
# before sending a single request, and records full per-target responses & SHA-256 digests.
worker_url = ENV.fetch("CF_AI_REVIEW_URL")
auth_token = ENV.fetch("CF_AUTH_TOKEN")
model = ENV.fetch("CF_AI_MODEL", "@cf/deepseek-ai/deepseek-v4.1-flash-1214")
max_lines = ENV.fetch("LEAK_FREE_MAX_LINES", "120").to_i

data_dir = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)
registry = JSON.parse(File.read(File.join(data_dir, "registry.json"), encoding: "utf-8"))
compare_input = JSON.parse(File.read(File.join(data_dir, "compare_input.json"), encoding: "utf-8"))
holdout_split = JSON.parse(File.read(File.join(data_dir, "holdout_split_v1.json"), encoding: "utf-8"))

repo_by_app = registry.fetch("apps").to_h { |a| [a.fetch("id"), a.fetch("name")] }
holdout_ids = holdout_split.fetch("holdout_ids")
holdout_targets = compare_input.fetch("targets").select { |t| holdout_ids.include?(t.fetch("id")) }

# Fetch real upstream sources in parallel using ONLY (id, app_id, file_path, commit)
src_cache = {}
mu = Mutex.new
q = Queue.new
holdout_targets.each { |t| q << t }

8.times.map do
  Thread.new do
    loop do
      t = begin; q.pop(true); rescue ThreadError; break; end
      repo = repo_by_app.fetch(t.fetch("app_id"))
      enc = t.fetch("file_path").split("/").map { |s| URI.encode_www_form_component(s) }.join("/")
      out, _e, st = Open3.capture3("gh", "api", "repos/#{repo}/contents/#{enc}?ref=#{t.fetch('commit')}")
      src = nil
      if st.success?
        j = JSON.parse(out)
        src = Base64.decode64(j["content"]).force_encoding("UTF-8") if j["encoding"] == "base64" && j["content"].is_a?(String)
      end
      mu.synchronize { src_cache[t.fetch("id")] = src }
    end
  end
end.each(&:join)

built = RailsFormal::Gap47LeakFreeInput.build_symmetric_inputs(
  targets: holdout_targets,
  max_lines: max_lines,
  source_loader: ->(sanitized) { src_cache[sanitized.fetch("target_id")] }
)
manifest = built.fetch("manifest")
input_audit = RailsFormal::Gap47IndependentAudit.inspect_input_generation(input_manifest: manifest)
raise "Refusing to run AI: input audit failed (#{input_audit['status']})" unless input_audit["safe_confirmed"] == true

def call_ai(worker_url, auth_token, model, file_path, snippet)
  uri = URI.parse(worker_url)
  resp = nil
  3.times do |attempt|
    http = Net::HTTP.new(uri.host, uri.port)
    http.use_ssl = (uri.scheme == "https")
    http.read_timeout = 120
    req = Net::HTTP::Post.new(uri.request_uri)
    req["Authorization"] = "Bearer #{auth_token}"
    req["Content-Type"] = "application/json"
    req.body = JSON.generate({ "model" => model, "file_path" => file_path, "snippet" => snippet })
    resp = http.request(req)
    break unless [401, 404, 429, 502, 503].include?(resp.code.to_i) && attempt < 2
    sleep(2 * (attempt + 1))
  end
  return { "http_status" => resp.code.to_i, "parsed" => false, "error" => resp.body.to_s[0, 200] } unless resp.code.to_i == 200

  body = JSON.parse(resp.body)
  raw_resp = body.dig("raw", "choices", 0, "message", "content") || body.dig("raw", "response")
  parsed =
    if raw_resp.is_a?(Hash) && raw_resp.key?("flagged")
      raw_resp
    else
      m = raw_resp.to_s.match(/\{[^{}]*"flagged"[^{}]*\}/m)
      m ? JSON.parse(m[0]) : nil
    end

  if parsed
    {
      "http_status" => 200,
      "parsed" => true,
      "flagged" => (parsed["flagged"] == true),
      "defect_class" => parsed["defect_class"].to_s,
      "reason" => parsed["reason"].to_s[0, 200]
    }
  else
    { "http_status" => 200, "parsed" => false, "raw_excerpt" => raw_resp.to_s[0, 200] }
  end
rescue StandardError => e
  { "http_status" => 0, "parsed" => false, "error" => "#{e.class}: #{e.message}" }
end

meta_by_id = holdout_targets.to_h { |t| [t.fetch("id"), t] }
inputs = built.fetch("inputs")
results = Array.new(inputs.length)
work_q = Queue.new
inputs.each_with_index { |inp, idx| work_q << [inp, idx] }

t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC)
6.times.map do
  Thread.new do
    loop do
      pair = begin; work_q.pop(true); rescue ThreadError; break; end
      inp, idx = pair
      tid = inp.fetch("target_id")
      meta = meta_by_id.fetch(tid)
      ai = inp["snippet"] ? call_ai(worker_url, auth_token, model, inp["file_path"], inp["snippet"]) : { "parsed" => false, "error" => "missing_snippet" }
      outcome =
        if ai["parsed"] == true
          if meta["ground_truth"] == "defect"
            ai["flagged"] ? "detected" : "missed"
          else
            ai["flagged"] ? "false_positive" : "true_negative"
          end
        else
          "unknown"
        end
      results[idx] = {
        "target_id" => tid,
        "app_id" => inp["app_id"],
        "file_path" => inp["file_path"],
        "commit" => inp["commit"],
        "source_sha256" => inp["source_sha256"],
        "snippet_sha256" => inp["snippet_sha256"],
        "ground_truth" => meta["ground_truth"],
        "outcome" => outcome,
        "ai_response_sha256" => RailsFormal::Gap47IndependentAudit.canonical_response_sha256(ai),
        "ai" => ai
      }
    end
  end
end.each(&:join)
elapsed = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - t0).round(3)

tp = results.count { |r| r["outcome"] == "detected" }
fp = results.count { |r| r["outcome"] == "false_positive" }
fn = results.count { |r| r["outcome"] == "missed" }
tn = results.count { |r| r["outcome"] == "true_negative" }
unk = results.count { |r| r["outcome"] == "unknown" }

summary = RailsFormal::VerificationPipeline.compare_arms([
  {
    "arm_id" => "deepseek_v4_1_flash_leak_free_holdout_30",
    "tp" => tp, "fp" => fp, "fn" => fn, "tn" => tn, "unknown" => unk, "not_run" => 0
  }
]).fetch("arms").first

out_doc = {
  "schema_version" => 1,
  "kind" => "rails_formal_gap_47_leak_free_workers_ai_run",
  "issue_id" => 47,
  "work_id" => "RF47.W5",
  "executed_at" => Time.now.utc.iso8601,
  "elapsed_seconds" => elapsed,
  "model" => model,
  "holdout_split_sha256" => holdout_split["split_sha256"],
  "input_generation_manifest" => manifest,
  "input_generation_audit" => input_audit,
  "raw_flagged_summary_pending_root_cause_adjudication" => summary,
  "note" => "Raw flagged outcomes on leak-free symmetric head_lines_120 inputs (safe_confirmed=true). Per-target root-cause adjudication is still required before equating flagged defects with confirmed root-cause TP.",
  "results" => results
}

out_path = File.join(data_dir, "runs", "leak_free_holdout_30_deepseek.json")
File.write(out_path, JSON.pretty_generate(out_doc) + "\n", encoding: "utf-8")
puts "LEAK_FREE_AI_RUN=#{out_path} SAFE=#{input_audit['safe_confirmed']} COUNTS=#{summary['counts']} PREC=#{summary['precision']} REC=#{summary['recall_decided']} FPR=#{summary['control_fpr_decided']} BAL_ACC=#{summary['balanced_accuracy']} ELAPSED=#{elapsed}s"
