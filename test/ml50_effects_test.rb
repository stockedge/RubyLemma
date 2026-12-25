# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_effects"

class ML50EffectsTest < Minitest::Test
  E = ML50::Effects

  def test_visibility_and_rollback
    rolled = E.run(atomic: true, fault: 1)
    partial = E.run(atomic: false, fault: 1)
    assert_equal [0, 1], rolled[-2].values_at("durable", "pending")
    assert_equal [1, 0], partial[-2].values_at("durable", "pending")
    assert_equal ["rollback", 0, 0, 0, 0], rolled.last.values_at("phase", "durable", "pending", "http", "queued")
    assert_equal ["partial", 1, 0, 0, 0], partial.last.values_at("phase", "durable", "pending", "http", "queued")
  end

  def test_external_failures_preserve_commit_and_stop_delivery
    calls = 0
    clock = -> { calls += 1; 112 }
    [0, 2, 3].zip([["queued", 200, 1], ["http_failed", 503, 0], ["queue_failed", 200, 0]]).each do |fault, last|
      trace = E.run(atomic: true, fault: fault, clock: clock)
      assert_equal %w[start clock read first commit], trace.first(5).map { |s| s["phase"] }
      assert_equal last, trace.last.values_at("phase", "http", "queued")
      assert trace.drop(4).all? { |s| s["durable"] == 2 && s["pending"].zero? }
      assert trace.take(5).all? { |s| s["http"].zero? && s["queued"].zero? }
    end
    assert_equal 3, calls
    assert_raises(E::ReplayError) { E.run(atomic: true, fault: 0, clock: -> { nil }) }
    assert_raises(E::ReplayError) { E.run(atomic: true, fault: 4) }
  end

  def test_quint_replay_and_altered_traces
    report = ML50::EffectsReplay.new.run
    assert_equal 11, report[:statements].size
    assert_equal 8, report[:traces].size
    assert_equal "unproved", report.dig(:liveness, :status)
    assert_equal %w[partial http_failed], report[:counterexamples].map { |r| r[:terminal]["phase"] }
    doc = report[:counterexamples].first.fetch(:itf)
    mutations = [
      ->(d) { d["#meta"]["status"] = "ok" },
      ->(d) { d["#meta"]["source"] = "other.qnt" },
      ->(d) { d["states"].delete_at(1) },
      ->(d) { d["states"][1]["s"]["fault"] = { "#bigint" => "2" } },
      ->(d) { d["states"][2]["s"]["phase"] = "clock" },
      ->(d) { d["states"][3]["s"]["durable"] = { "#bigint" => "0" } },
      ->(d) { d["states"].last["s"]["http"] = 0 },
      ->(d) { d["states"].last["s"]["extra"] = true }
    ]
    mutations.each do |mutate|
      altered = JSON.parse(JSON.generate(doc))
      mutate.call(altered)
      assert_raises(E::ReplayError) { E.replay(altered, "buggy") }
    end
    assert_raises(E::ReplayError) { E.replay(doc, "outage") }
  end

  def test_axiom_audit_rejects_sorry_and_wrong_proposition_name
    ["'test' depends on axioms: [sorryAx]", "'test' does not depend on any axioms"].each do |line|
      assert_raises(RuntimeError) { ML50::LeanAudit.consume([line, "other : True"], ["test"], namespace: "N") }
    end
  end
end
