# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/gap_47_leak_free_input"
require_relative "../lib/rails_formal/gap_47_independent_audit"

data_dir = File.expand_path("../external_evaluations/oss_5apps_100defects", __dir__)
registry = JSON.parse(File.read(File.join(data_dir, "registry.json"), encoding: "utf-8"))
cmp = JSON.parse(File.read(File.join(data_dir, "compare_input.json"), encoding: "utf-8"))
app_splits = registry.fetch("apps").to_h { |app| [app.fetch("id"), app.fetch("split")] }

split = RailsFormal::Gap47LeakFreeInput.split_holdout(cmp.fetch("targets"), holdout_ratio: 0.25, app_splits: app_splits)
split_path = File.join(data_dir, "holdout_split_v1.json")
File.write(split_path, JSON.pretty_generate(split) + "\n", encoding: "utf-8")

puts "HOLDOUT_SPLIT=#{split_path} TOTAL=#{split['total_targets']} HOLDOUT=#{split['holdout_count']} TRAIN_DEV=#{split['train_dev_count']} SHA=#{split['split_sha256'][0, 12]}"
