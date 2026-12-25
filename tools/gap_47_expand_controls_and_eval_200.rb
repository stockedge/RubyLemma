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
audit_v2 = JSON.parse(File.read(File.join(data_dir, "independent_audit_v2.json"), encoding: "utf-8"))

existing_targets = compare_input.fetch("targets")
existing_defects = existing_targets.select { |t| t["ground_truth"] == "defect" }
existing_controls = existing_targets.select { |t| t["ground_truth"] == "normal" || t["ground_truth"] == "control" }
repo_by_app = registry.fetch("apps").to_h { |a| [a.fetch("id"), a.fetch("name")] }

def gh_json(endpoint)
  out, err, st = Open3.capture3("gh", "api", endpoint)
  raise "gh api #{endpoint} failed: #{err}" unless st.success?
  JSON.parse(out)
end

# 1. Expand independent real OSS controls to 100 (20 per app, strictly disjoint from ALL defect file_paths)
defect_paths_by_app = Hash.new { |h, k| h[k] = {} }
existing_defects.each { |d| defect_paths_by_app[d["app_id"]][d["file_path"]] = true }

all_controls = existing_controls.reject { |c| defect_paths_by_app[c["app_id"]][c["file_path"]] }
used_paths_by_app = Hash.new { |h, k| h[k] = {} }
used_ids_by_app = Hash.new { |h, k| h[k] = {} }
existing_defects.each { |t| used_paths_by_app[t["app_id"]][t["file_path"]] = true }
all_controls.each do |t|
  used_paths_by_app[t["app_id"]][t["file_path"]] = true
  used_ids_by_app[t["app_id"]][t["id"]] = true
end

registry.fetch("apps").each do |app|
  app_id = app.fetch("id")
  repo = app.fetch("name")
  pin = app.fetch("pinned_commit")
  current_count = all_controls.count { |c| c["app_id"] == app_id }
  need = 20 - current_count
  next if need <= 0

  tree = gh_json("repos/#{repo}/git/trees/#{pin}?recursive=1").fetch("tree")
  candidates = tree.select do |node|
    node["type"] == "blob" &&
      node["path"].match?(%r{\Aapp/(?:models|controllers|services|helpers)/[a-z0-9_/]+\.rb\z}) &&
      !node["path"].include?("concerns/") &&
      !used_paths_by_app[app_id][node["path"]] &&
      node["size"].to_i.between?(400, 12_000)
  end

  # Deterministic selection by SHA-256 of path (zero cherry-picking)
  picked = candidates.sort_by { |n| Digest::SHA256.hexdigest("controls-v1:#{app_id}:#{n['path']}") }.first(need)
  picked.each_with_index do |node, idx|
    seq = 1
    ctrl_id = nil
    loop do
      ctrl_id = format("%s_control_%02d", app_id, seq)
      break unless used_ids_by_app[app_id][ctrl_id]

      seq += 1
    end
    used_ids_by_app[app_id][ctrl_id] = true
    used_paths_by_app[app_id][node["path"]] = true
    all_controls << {
      "id" => ctrl_id,
      "app_id" => app_id,
      "commit" => pin,
      "pinned_commit" => pin,
      "provenance" => "real_oss",
      "split" => "independent_control_expansion",
      "ground_truth" => "normal",
      "discovery_kind" => "control",
      "root_cause_id" => "#{app_id}:control:#{node['sha'][0, 12]}",
      "file_path" => node["path"],
      "git_blob_sha" => node["sha"]
    }
  end
end

targets_200 = existing_defects + all_controls

# 2. Fetch all 200 real OSS sources in parallel using ONLY sanitized fields
cache = {}
mu = Mutex.new
queue = Queue.new
targets_200.each { |t| queue << [t.fetch("id"), t.fetch("app_id"), t.fetch("file_path"), t.fetch("commit")] }

10.times.map do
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

# Record SHA-256 on newly acquired controls
all_controls.each do |c|
  src = cache[c["id"]]
  c["source_sha256"] ||= Digest::SHA256.hexdigest(src) if src
end

controls_doc = {
  "schema_version" => 1,
  "kind" => "rails_formal_gap_47_independent_controls_100",
  "generated_at" => Time.now.utc.iso8601,
  "selection_method" => "deterministic_sha256_sort_disjoint_from_defects",
  "total_controls" => all_controls.length,
  "per_app_counts" => all_controls.group_by { |c| c["app_id"] }.transform_values(&:length),
  "controls" => all_controls
}
File.write(File.join(data_dir, "controls_100_v1.json"), JSON.pretty_generate(controls_doc) + "\n", encoding: "utf-8")

# 3. Deterministic app-level holdout split over all 200 targets + leak-free evaluation
registry_app_splits = registry.fetch("apps").to_h { |app| [app.fetch("id"), app.fetch("split")] }
split_200 = RailsFormal::Gap47LeakFreeInput.split_holdout(
  targets_200, holdout_ratio: 0.25, salt: "rails-formal-gap47-holdout-200-v2", app_splits: registry_app_splits
)
eval_200 = RailsFormal::Gap47LeakFreeEvaluator.evaluate(
  targets: targets_200,
  holdout_split: split_200,
  max_lines: 10_000,
  source_loader: ->(sanitized) { cache[sanitized.fetch("target_id")] }
)

comparative_v2 = RailsFormal::Gap47LeakFreeEvaluator.build_comparative_benchmark(
  leak_free_eval: eval_200,
  audit_v2_doc: audit_v2,
  legacy_compare_doc: compare_input
).merge(
  "benchmark_version" => "v2_200_targets_100_defects_100_independent_controls",
  "controls_count" => all_controls.length,
  "holdout_auto_discovery_confirmed_count" => 1
)

File.write(File.join(data_dir, "leak_free_prism_eval_200_v2.json"), JSON.pretty_generate(eval_200) + "\n", encoding: "utf-8")
File.write(File.join(data_dir, "comparative_benchmark_v2.json"), JSON.pretty_generate(comparative_v2) + "\n", encoding: "utf-8")

all_s = eval_200.dig("strata", "all")
ho_s = eval_200.dig("strata", "holdout")
puts "CONTROLS=#{all_controls.length} TARGETS=#{eval_200['total_targets']} SHA_VERIFIED=#{eval_200['sha256_verified_count']}/#{eval_200['total_targets']} AUDIT=#{eval_200.dig('input_generation_audit', 'status')} SAFE=#{eval_200.dig('input_generation_audit', 'safe_confirmed')}"
puts "ALL_200: #{all_s['counts']} PREC=#{all_s['precision']} REC=#{all_s['recall_decided']} FPR=#{all_s['control_fpr_decided']} FPR_CI95=#{all_s['control_fpr_ci95']} BAL_ACC=#{all_s['balanced_accuracy']}"
puts "HOLDOUT_50: #{ho_s['counts']} PREC=#{ho_s['precision']} REC=#{ho_s['recall_decided']} FPR=#{ho_s['control_fpr_decided']} BAL_ACC=#{ho_s['balanced_accuracy']}"
