# frozen_string_literal: true

require "fileutils"
require_relative "../lib/rails_formal/architecture"

# Matched edits on the two Ruby implementations. These runs measure the
# recorded examples' sensitivity, not the strength of a Lean theorem.
module BidirectionalMutations
  module_function

  ROOT = File.expand_path("..", __dir__)
  A = RailsFormal::Architecture
  PLANS = {
    "paid_leave" => {
      "credit_used_days" => [["total - used", "total + used"],
                             ["\n    [total - used, 0].max", "\n    used <= total ? total + used : 0"]],
      "reverse_carryover_cap" => [["[remaining_days, cap].min", "[remaining_days, cap].max"],
                                  ["unused_days <= max_carryover", "unused_days.zero? || unused_days >= max_carryover"]]
    },
    "authorization" => {
      "deny_at_limit" => [["action.fetch(:amount) <=", "action.fetch(:amount) <"],
                          ["amount_9 <= approval_limit_3", "amount_9 < approval_limit_3"]],
      "invert_approval_identity" => [["!same_person && supervises", "same_person && supervises"],
                                     ["employee_id_5 == employee_id_6", "employee_id_5 != employee_id_6"]]
    }
  }.freeze

  def mismatches(vectors, run)
    raise "incomplete execution" unless run["status"] == "ok" && run["exit_status"].eql?(0)
    rows = run.fetch("results")
    ids = vectors.map { |vector| vector.fetch("id") }
    unless !ids.empty? && ids.uniq == ids && rows.map { |row| row.fetch("id") } == ids
      raise "missing, duplicated or reordered vector results"
    end
    vectors.zip(rows).filter_map do |vector, row|
      raise "unexpected runtime error for #{vector['id']}" if row.key?("error")
      vector.fetch("id") unless row.fetch("value").eql?(vector.fetch("expected"))
    end
  end

  def measure(name, plan)
    path = File.join(ROOT, "test/fixtures/evaluation/bidirectional", "#{name}.json")
    spec = JSON.parse(File.read(path, encoding: "utf-8"))
    vectors = spec.fetch("vectors").reject { |row| row["precondition"] }
    paths = %w[compiler_free compiler_backed].each_with_index.to_h do |id, index|
      config = spec.fetch("paths").fetch(id)
      baseline = A.run_path(id, config, vectors, root: ROOT, runner: A.method(:default_runner))
      raise "baseline mismatch" unless mismatches(vectors, baseline).empty?
      source = File.read(File.join(ROOT, config.fetch("artifact")), encoding: "utf-8")
      mutations = Dir.mktmpdir do |dir|
        FileUtils.cp(File.join(ROOT, "rails_example/app/verified/lean_runtime.rb"), dir) if index == 1
        plan.map do |fault, changes|
          from, to = changes.fetch(index)
          raise "ambiguous mutation #{fault}" unless source.scan(from).one? && from != to
          mutated = source.sub(from, to)
          file = File.join(dir, "#{fault}.rb")
          File.write(file, mutated)
          run = A.default_runner(id, config.merge("artifact" => file), vectors, ROOT)
          detected = mismatches(vectors, run)
          { "fault" => fault, "from" => from, "to" => to,
            "mutated_sha256" => Digest::SHA256.hexdigest(mutated),
            "stdout_sha256" => run.fetch("stdout_sha256"), "detected_by" => detected }
        end
      end
      [id, { "artifact" => config.fetch("artifact"), "sha256" => config.fetch("sha256"),
             "baseline_stdout_sha256" => baseline.fetch("stdout_sha256"),
             "detected" => mutations.count { |m| m.fetch("detected_by").any? },
             "total" => mutations.length, "mutations" => mutations }]
    end
    matched = paths.values.map { |path| path.fetch("mutations").map { |m| m.fetch("detected_by") } }.uniq.one?
    { "core" => name, "spec_sha256" => RailsFormal::StableDigest.sha256(spec),
      "same_detecting_vectors" => matched,
      "vectors" => vectors.map { |v| v.fetch("id") }, "paths" => paths }
  end

  def report
    { "schema_version" => 1, "ruby" => RUBY_VERSION,
      "scope" => "Matched injected Ruby defects on shared valid inputs only. No theorem or human-study result.",
      "cores" => PLANS.map { |name, plan| measure(name, plan) } }
  end
end

puts JSON.pretty_generate(BidirectionalMutations.report) if $PROGRAM_NAME == __FILE__
