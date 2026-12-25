# frozen_string_literal: true

require "base64"
require "digest"
require "json"
require "open3"
require "time"
require "uri"
require_relative "../lib/rails_formal/gap_47_leak_free_evaluator"
require_relative "../lib/rails_formal/gap_47_leak_free_input"

data_dir = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)
registry = JSON.parse(File.read(File.join(data_dir, "registry.json"), encoding: "utf-8"))
compare_input = JSON.parse(File.read(File.join(data_dir, "compare_input.json"), encoding: "utf-8"))
controls_100 = JSON.parse(File.read(File.join(data_dir, "controls_100_v1.json"), encoding: "utf-8"))
audit_v2 = JSON.parse(File.read(File.join(data_dir, "independent_audit_v2.json"), encoding: "utf-8"))

existing_defects = compare_input.fetch("targets").select { |t| t["ground_truth"] == "defect" }
all_controls = controls_100.fetch("controls").dup
repo_by_app = registry.fetch("apps").to_h { |a| [a.fetch("id"), a.fetch("name")] }

used_paths_by_app = Hash.new { |h, k| h[k] = {} }
existing_defects.each { |t| used_paths_by_app[t["app_id"]][t["file_path"]] = true }
all_controls.each { |t| used_paths_by_app[t["app_id"]][t["file_path"]] = true }

def gh_json(endpoint)
  out, err, st = Open3.capture3("gh", "api", endpoint)
  raise "gh api #{endpoint} failed: #{err}" unless st.success?
  JSON.parse(out)
end

# Collect candidate production Ruby files (app/ and lib/, strictly disjoint from defects)
pool_by_app = {}
registry.fetch("apps").each do |app|
  app_id = app.fetch("id")
  repo = app.fetch("name")
  pin = app.fetch("pinned_commit")
  tree = gh_json("repos/#{repo}/git/trees/#{pin}?recursive=1").fetch("tree")
  cands = tree.select do |node|
    node["type"] == "blob" &&
      node["path"].match?(%r{\A(?:app|lib)/[a-z0-9_/]+\.rb\z}) &&
      !used_paths_by_app[app_id][node["path"]] &&
      node["size"].to_i.between?(300, 15_000)
  end
  pool_by_app[app_id] = cands.sort_by { |n| Digest::SHA256.hexdigest("controls-600-v1:#{app_id}:#{n['path']}") }
end

# Round-robin deterministically until we reach 600 independent controls
app_ids = registry.fetch("apps").map { |a| a.fetch("id") }
pin_by_app = registry.fetch("apps").to_h { |a| [a.fetch("id"), a.fetch("pinned_commit")] }
seq_by_app = all_controls.group_by { |c| c["app_id"] }.transform_values(&:length)

while all_controls.length < 600
  added_any = false
  app_ids.each do |app_id|
    break if all_controls.length >= 600
    node = pool_by_app[app_id].shift
    next unless node

    seq_by_app[app_id] = (seq_by_app[app_id] || 0) + 1
    all_controls << {
      "id" => format("%s_control_%03d", app_id, seq_by_app[app_id]),
      "app_id" => app_id,
      "commit" => pin_by_app.fetch(app_id),
      "pinned_commit" => pin_by_app.fetch(app_id),
      "provenance" => "real_oss",
      "split" => "independent_control_600",
      "ground_truth" => "normal",
      "discovery_kind" => "control",
      "root_cause_id" => "#{app_id}:control:#{node['sha'][0, 12]}",
      "file_path" => node["path"],
      "git_blob_sha" => node["sha"]
    }
    added_any = true
  end
  break unless added_any
end

targets_700 = existing_defects + all_controls

# Fetch all 700 real OSS sources in parallel via git blobs / contents API (16 workers)
cache = {}
mu = Mutex.new
queue = Queue.new
targets_700.each { |t| queue << t }

16.times.map do
  Thread.new do
    loop do
      t = begin; queue.pop(true); rescue ThreadError; break; end
      repo = repo_by_app.fetch(t.fetch("app_id"))
      src = nil
      if t["git_blob_sha"]
        out, _e, st = Open3.capture3("gh", "api", "repos/#{repo}/git/blobs/#{t['git_blob_sha']}")
        if st.success?
          j = JSON.parse(out)
          src = Base64.decode64(j["content"]).force_encoding("UTF-8") if j["encoding"] == "base64" && j["content"].is_a?(String)
        end
      else
        enc = t.fetch("file_path").split("/").map { |s| URI.encode_www_form_component(s) }.join("/")
        out, _e, st = Open3.capture3("gh", "api", "repos/#{repo}/contents/#{enc}?ref=#{t.fetch('commit')}")
        if st.success?
          j = JSON.parse(out)
          src = Base64.decode64(j["content"]).force_encoding("UTF-8") if j["encoding"] == "base64" && j["content"].is_a?(String)
        end
      end
      mu.synchronize { cache[t.fetch("id")] = src }
    end
  end
end.each(&:join)

all_controls.each do |c|
  src = cache[c["id"]]
  c["source_sha256"] ||= Digest::SHA256.hexdigest(src) if src
end

controls_doc = {
  "schema_version" => 1,
  "kind" => "rails_formal_gap_47_independent_controls_600",
  "generated_at" => Time.now.utc.iso8601,
  "selection_method" => "deterministic_sha256_round_robin_disjoint_from_defects",
  "total_controls" => all_controls.length,
  "per_app_counts" => all_controls.group_by { |c| c["app_id"] }.transform_values(&:length),
  "controls" => all_controls
}
File.write(File.join(data_dir, "controls_600_v1.json"), JSON.pretty_generate(controls_doc) + "\n", encoding: "utf-8")

registry_app_splits = registry.fetch("apps").to_h { |app| [app.fetch("id"), app.fetch("split")] }
split_700 = RailsFormal::Gap47LeakFreeInput.split_holdout(
  targets_700, holdout_ratio: 0.25, salt: "rails-formal-gap47-holdout-700-v3", app_splits: registry_app_splits
)
eval_700 = RailsFormal::Gap47LeakFreeEvaluator.evaluate(
  targets: targets_700,
  holdout_split: split_700,
  max_lines: 10_000,
  source_loader: ->(sanitized) { cache[sanitized.fetch("target_id")] }
)

# Keep summary compact (omit full 700-item findings array from summary report; store per_target compactly)
compact_eval = eval_700.merge(
  "per_target" => eval_700.fetch("per_target").map { |r| r.reject { |k, _| k == "findings" } }
)
File.write(File.join(data_dir, "leak_free_prism_eval_700_v3.json"), JSON.pretty_generate(compact_eval) + "\n", encoding: "utf-8")

all_s = eval_700.dig("strata", "all")
ho_s = eval_700.dig("strata", "holdout")
puts "CONTROLS=#{all_controls.length} PER_APP=#{controls_doc['per_app_counts']} TARGETS=#{eval_700['total_targets']} SHA_VERIFIED=#{eval_700['sha256_verified_count']}/#{eval_700['total_targets']} SAFE=#{eval_700.dig('input_generation_audit', 'safe_confirmed')}"
puts "ALL_700: #{all_s['counts']} PREC=#{all_s['precision']} REC=#{all_s['recall_decided']} FPR=#{all_s['control_fpr_decided']} FPR_CI95=#{all_s['control_fpr_ci95']} BAL_ACC=#{all_s['balanced_accuracy']}"
puts "HOLDOUT_175: #{ho_s['counts']} PREC=#{ho_s['precision']} REC=#{ho_s['recall_decided']} FPR=#{ho_s['control_fpr_decided']} BAL_ACC=#{ho_s['balanced_accuracy']}"
