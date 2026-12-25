# frozen_string_literal: true
require "json"

module TargetIdentity160
  module_function

  def inputs
    %w[rails_formal/ml50/snapshot ml50/registry/tiobe_50 ml50/registry/dashboard
       rails_formal/ml50/observations/tiobe-2026-12
       rails_formal/ml50/observations/target-diff-2026-12].map do |path|
      JSON.parse(File.binread(File.expand_path("../#{path}.json", __dir__)))
    end
  end

  def index(rows, key)
    by_key = rows.to_h { |row| [row.fetch(key),row] }
    raise "invalid #{key}" unless by_key.size == 50 && rows.size == 50 && !by_key.key?(nil)
    by_key
  end

  def check(snapshot, registry, dashboard, observation, diff)
    [observation,diff].each do |doc|
      raise "unapproved application" unless doc.fetch("status") == "unapproved" && doc.fetch("applied") == false
    end
    old = index(snapshot.fetch("languages"),"tiobe_name")
    index(old.values,"ml50_id")
    index(old.values,"issue")
    observed = index(observation.fetch("languages"),"name")
    raise "invalid ranks" unless old.values.map { |r| r.fetch("tiobe_rank") }.sort == (1..50).to_a &&
                                 observed.values.map { |r| r.fetch("rank") }.sort == (1..50).to_a
    ids = {}
    [registry,dashboard].each do |doc|
      rows = index(doc.fetch("languages"),"tiobe_name")
      index(rows.values,"id")
      old.each do |name, base|
        r = rows.fetch(name)
        ids[name] ||= r.fetch("id")
        raise "misbound #{name}" unless ids[name] == r.fetch("id") &&
          base.fetch("issue") == r.fetch("issue_number") && base.fetch("tiobe_rank") == r.fetch("tiobe_rank")
      end
    end
    expected = (old.keys | observed.keys).map do |name|
      base = old[name]
      a = base&.fetch("tiobe_rank")
      b = observed[name]&.fetch("rank")
      change = if !a then "added"
               elsif !b then "dropped"
               elsif a == b then "unchanged"
               else "moved"
               end
      {"name"=>name, "previous_rank"=>a, "observed_rank"=>b, "change"=>change,
       "previous_id"=>base&.fetch("ml50_id"), "previous_issue"=>base&.fetch("issue")}
    end
    raise "identity drift" unless expected.sort_by { |r| r["name"] } == diff.fetch("languages").sort_by { |r| r["name"] }
    counts = expected.map { |r| r["change"] }.tally
    raise "count drift" unless counts == diff.fetch("counts")
    counts
  end
end

puts TargetIdentity160.check(*TargetIdentity160.inputs) if $PROGRAM_NAME == __FILE__
