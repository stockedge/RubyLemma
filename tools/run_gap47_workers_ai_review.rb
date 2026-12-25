#!/usr/bin/env ruby
# frozen_string_literal: true

require "base64"
require "json"
require "net/http"
require "open3"
require "time"
require "uri"

# Executes real Cloudflare Workers AI (`ai_review`) baseline on all 120 real OSS
# targets in `external_evaluations/oss_5apps_100defects/` and updates
# `compare_input.json` with real observed outcomes (never fabricating results).
worker_url = ENV.fetch("CF_AI_REVIEW_URL")
auth_token = ENV.fetch("CF_AUTH_TOKEN")
model = ENV.fetch("CF_AI_MODEL", "@cf/meta/llama-3.1-8b-instruct")
data_dir = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)

registry = JSON.parse(File.read(File.join(data_dir, "registry.json"), encoding: "utf-8"))
compare_input = JSON.parse(File.read(File.join(data_dir, "compare_input.json"), encoding: "utf-8"))

repo_by_app = registry.fetch("apps").to_h { |a| [a["id"], a["name"]] }
changed_lines_by_id = {}
registry.fetch("apps").each do |a|
  Array(a["historical_defects"]).each { |d| changed_lines_by_id[d["id"]] = Array(d["changed_lines"]) }
end

targets = compare_input.fetch("targets")
only_unknown = ENV["CF_ONLY_UNKNOWN"] == "1"
existing_path = File.join(data_dir, "ai_review_workers_ai.json")
existing_by_id =
  if only_unknown && File.file?(existing_path)
    JSON.parse(File.read(existing_path, encoding: "utf-8")).fetch("results", []).to_h { |r| [r["target_id"], r] }
  else
    {}
  end

queue = Queue.new
results = Array.new(targets.length)
to_run_count = 0
targets.each_with_index do |t, i|
  prev = existing_by_id[t["id"]]
  if only_unknown && prev && prev["outcome"] != "unknown"
    results[i] = prev
  else
    queue << [t, i]
    to_run_count += 1
  end
end

mu = Mutex.new
done_count = 0
warn "[ai_review] starting run to_run=#{to_run_count}/#{targets.length}"

def fetch_snippet(repo, path, sha, changed_lines)
  enc = path.split("/").map { |s| URI.encode_www_form_component(s) }.join("/")
  out, _err, st = Open3.capture3("gh", "api", "repos/#{repo}/contents/#{enc}?ref=#{sha}")
  return nil unless st.success?

  data = JSON.parse(out)
  return nil unless data["encoding"] == "base64" && data["content"].is_a?(String)

  src = Base64.decode64(data["content"]).force_encoding("UTF-8")
  lines = src.lines
  return lines.first(80).join if changed_lines.empty?

  picked = {}
  changed_lines.each do |ln|
    ([1, ln - 10].max..[lines.length, ln + 10].min).each { |k| picked[k] = true }
  end
  picked.keys.sort.map { |k| "#{k}: #{lines[k - 1]}" }.join
rescue StandardError
  nil
end

def call_workers_ai(worker_url, auth_token, model, file_path, snippet)
  uri = URI.parse(worker_url)
  http = Net::HTTP.new(uri.host, uri.port)
  http.use_ssl = true
  http.read_timeout = 150
  req = Net::HTTP::Post.new(uri.request_uri)
  req["Authorization"] = "Bearer #{auth_token}"
  req["Content-Type"] = "application/json"
  req.body = JSON.generate({ "model" => model, "file_path" => file_path, "snippet" => snippet })
  resp = http.request(req)
  return { "http_status" => resp.code.to_i, "error" => resp.body[0, 200] } unless resp.code.to_i == 200

  body = JSON.parse(resp.body)
  raw_resp = body.dig("raw", "choices", 0, "message", "content") || body.dig("raw", "response")
  parsed =
    if raw_resp.is_a?(Hash) && raw_resp.key?("flagged")
      raw_resp
    else
      text = raw_resp.to_s
      json_match = text.match(/\{[^{}]*"flagged"[^{}]*\}/m)
      json_match ? JSON.parse(json_match[0]) : nil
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
  { "http_status" => 0, "error" => "#{e.class}: #{e.message}" }
end

workers = 6.times.map do
  Thread.new do
    loop do
      pair = begin
        queue.pop(true)
      rescue ThreadError
        break
      end
      t, idx = pair
      repo = repo_by_app.fetch(t["app_id"])
      snippet = fetch_snippet(repo, t["file_path"], t["commit"], changed_lines_by_id[t["id"]] || [])
      ai = snippet ? call_workers_ai(worker_url, auth_token, model, t["file_path"], snippet) : { "error" => "snippet_fetch_failed" }

      outcome =
        if ai["parsed"] == true
          if t["ground_truth"] == "defect"
            ai["flagged"] ? "detected" : "missed"
          else
            ai["flagged"] ? "false_positive" : "true_negative"
          end
        else
          "unknown"
        end

      results[idx] = {
        "target_id" => t["id"],
        "app_id" => t["app_id"],
        "ground_truth" => t["ground_truth"],
        "outcome" => outcome,
        "ai" => ai
      }
      mu.synchronize do
        done_count += 1
        warn "[ai_review] #{done_count}/#{to_run_count}" if (done_count % 10).zero? || done_count == to_run_count
      end
    end
  end
end
workers.each(&:join)

outcome_by_target = results.to_h { |r| [r["target_id"], r["outcome"]] }
compare_input.fetch("rows").each do |row|
  next unless row["method"] == "ai_review"

  row["outcome"] = outcome_by_target.fetch(row["target_id"])
end
compare_input["budget"]["ai_review_model"] = model
compare_input["budget"]["notes"] = "Same-target budget; static_analysis, rails_formal, and ai_review (Cloudflare Workers AI #{model}) executed on all 120 real OSS targets; rspec/pbt/quint not_run; smt/lean out_of_scope."

File.write(File.join(data_dir, "compare_input.json"), "#{JSON.pretty_generate(compare_input)}\n", encoding: "utf-8")
File.write(
  File.join(data_dir, "ai_review_workers_ai.json"),
  "#{JSON.pretty_generate({ 'executed_at' => Time.now.utc.iso8601, 'model' => model, 'count' => results.length, 'results' => results })}\n",
  encoding: "utf-8"
)

tally = results.group_by { |r| r["outcome"] }.transform_values(&:length)
puts "AI_REVIEW_DONE count=#{results.length} tally=#{JSON.generate(tally)}"
