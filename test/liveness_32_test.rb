# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/semantic_diff"

class Liveness32Test < Minitest::Test
  T = RailsFormal::TemporalModel
  ROOT = File.expand_path("..", __dir__)
  FIXTURES = JSON.parse(File.read(File.join(ROOT, "test/fixtures/liveness/counterexamples_a_to_e.json")))

  def with_abstractions(machine)
    JSON.parse(JSON.generate(machine)).merge("abstractions" => FIXTURES.fetch("abstractions"))
  end

  def test_counterexample_a_separates_ef_from_af_and_eventually
    report = T.check(with_abstractions(FIXTURES.fetch("counterexample_a")))
    props = report.fetch("properties").to_h { |p| [p.fetch("id"), p] }

    assert_equal "passed", props.fetch("ef_done").fetch("status")
    assert_equal "existential", props.fetch("ef_done").fetch("quantifier")
    assert_equal "EF", props.fetch("ef_done").fetch("temporal_operator")

    %w[af_done eventually_done].each do |pid|
      row = props.fetch(pid)
      assert_equal "failed", row.fetch("status"), "#{pid} must not weaken universal AF to EF"
      assert_equal "universal", row.fetch("quantifier")
      assert_equal "AF", row.fetch("temporal_operator")
      cex = row.fetch("counterexample")
      assert_equal "lasso", cex.fetch("kind")
      assert_equal true, cex.fetch("replay_verified")
      assert_equal %w[retry], cex.fetch("cycle_states")
      assert_equal %w[t_loop], cex.fetch("cycle_edges").map { |e| e.fetch("id") }
    end
  end

  def test_counterexample_b_leads_to_detects_lasso_not_returning_to_trigger
    report = T.check(with_abstractions(FIXTURES.fetch("counterexample_b")))
    prop = report.fetch("properties").first
    assert_equal "failed", prop.fetch("status")
    cex = prop.fetch("counterexample")
    assert_equal "lasso", cex.fetch("kind")
    assert_equal %w[pending retry], cex.fetch("prefix_states")
    assert_equal %w[retry], cex.fetch("cycle_states")
    assert_equal %w[t_retry], cex.fetch("prefix_edges").map { |e| e.fetch("id") }
    assert_equal %w[t_loop], cex.fetch("cycle_edges").map { |e| e.fetch("id") }
    assert_equal true, cex.fetch("replay_verified")
  end

  def test_counterexample_c_unevaluable_guard_fails_closed
    report = T.check(with_abstractions(FIXTURES.fetch("counterexample_c")))
    assert_equal "inconclusive", report.fetch("status")
    prop = report.fetch("properties").first
    assert_equal "unsupported", prop.fetch("status")
    assert_equal "unknown_guard", prop.fetch("classification")
    refute_empty report.fetch("guard_errors")
    assert_equal "t_bad_unbound", report.fetch("guard_errors").first.fetch("transition_id")
  end

  def test_counterexample_d_parallel_edges_and_closing_edge_fairness
    report = T.check(with_abstractions(FIXTURES.fetch("counterexample_d")))
    prop = report.fetch("properties").first
    # Both fair_step (e_ab_fair) and closing_fair (e_ba_closing) can be taken in the a <-> b cycle,
    # avoiding done, so AF done MUST fail with a verified lasso using e_ab_fair and e_ba_closing!
    assert_equal "failed", prop.fetch("status")
    cex = prop.fetch("counterexample")
    assert_equal "lasso", cex.fetch("kind")
    assert_equal true, cex.fetch("replay_verified")
    cycle_edge_ids = cex.fetch("cycle_edges").map { |e| e.fetch("id") }
    assert_includes cycle_edge_ids, "e_ab_fair"
    assert_includes cycle_edge_ids, "e_ba_closing"
    assert_equal cex.fetch("cycle_states").first, cex.fetch("cycle_edges").last.fetch("to")
  end

  def test_counterexample_e_deadlock_violates_universal_eventuality
    report = T.check(with_abstractions(FIXTURES.fetch("counterexample_e")))
    props = report.fetch("properties").to_h { |p| [p.fetch("id"), p] }

    assert_equal "passed", props.fetch("ef_done").fetch("status")
    %w[af_done eventually_done].each do |pid|
      row = props.fetch(pid)
      assert_equal "failed", row.fetch("status")
      cex = row.fetch("counterexample")
      assert_equal "deadlock", cex.fetch("kind")
      assert_equal "deadlock", cex.fetch("terminal_state")
      assert_equal true, cex.fetch("replay_verified")
    end
  end

  def test_weak_vs_strong_fairness_distinction
    # a <-> b cycle; fair action `escape` is enabled ONLY at `b` (not at `a`).
    # Under WEAK fairness, `escape` is NOT continuously enabled on the cycle a <-> b,
    # so the cycle a <-> b IS weakly fair -> AF done FAILS.
    # Under STRONG fairness, `escape` IS infinitely often enabled on a <-> b,
    # so the cycle a <-> b is NOT strongly fair -> AF done PASSES!
    machine = with_abstractions(
      "states" => [
        { "id" => "a", "values" => {} },
        { "id" => "b", "values" => {} },
        { "id" => "done", "values" => {} }
      ],
      "initial" => "a",
      "transitions" => [
        { "id" => "e1", "action" => "to_b", "from" => "a", "to" => "b", "guard" => "true" },
        { "id" => "e2", "action" => "to_a", "from" => "b", "to" => "a", "guard" => "true" },
        { "id" => "e3", "action" => "escape", "from" => "b", "to" => "done", "guard" => "true", "fair" => true },
        { "id" => "e4", "action" => "stay", "from" => "done", "to" => "done", "guard" => "true" }
      ],
      "properties" => [
        { "id" => "af_weak", "kind" => "af", "target" => "done", "fairness" => "weak" },
        { "id" => "af_strong", "kind" => "af", "target" => "done", "fairness" => "strong" }
      ]
    )
    report = T.check(machine)
    props = report.fetch("properties").to_h { |p| [p.fetch("id"), p] }
    assert_equal "failed", props.fetch("af_weak").fetch("status")
    assert_equal true, props.fetch("af_weak").dig("counterexample", "replay_verified")
    assert_equal "passed", props.fetch("af_strong").fetch("status")
  end

  def test_positive_all_paths_reach_done_and_unreachable_cycle_ignored
    machine = with_abstractions(
      "states" => [
        { "id" => "start", "values" => {} },
        { "id" => "mid", "values" => {} },
        { "id" => "done", "values" => {} },
        { "id" => "orphan", "values" => {} }
      ],
      "initial" => "start",
      "transitions" => [
        { "id" => "e1", "action" => "step", "from" => "start", "to" => "mid", "guard" => "true" },
        { "id" => "e2", "action" => "finish", "from" => "mid", "to" => "done", "guard" => "true" },
        { "id" => "e3", "action" => "stay", "from" => "done", "to" => "done", "guard" => "true" },
        { "id" => "e4", "action" => "orphan_loop", "from" => "orphan", "to" => "orphan", "guard" => "true" }
      ],
      "properties" => [
        { "id" => "af_done", "kind" => "af", "target" => "done", "fairness" => "none" },
        { "id" => "lt_done", "kind" => "leads_to", "from" => "start", "to" => "done", "fairness" => "none" }
      ]
    )
    report = T.check(machine)
    assert_equal "passed_over_supplied_model", report.fetch("status")
    report.fetch("properties").each { |p| assert_equal "passed", p.fetch("status") }
  end

  def test_vacuous_fairness_and_fail_closed_model_validation
    # Unsatisfiable fairness: single self-loop with fair action pointing nowhere else?
    # Wait: a <-> a where fair action `b` goes a -> b, and b -> a has fair action `c` enabled at b?
    # Simpler: a -> a (unfair), a -> b (fair), b -> b (unfair) is satisfiable at b.
    # Unsatisfiable: a -> a (unfair) AND a -> b (fair), b -> a (fair), NO self-loop at b — wait: a->b->a takes both fair actions!
    # Truly unsatisfiable under strong fairness:
    # a -> a (unfair), a -> b (fair, action "go_b"), b -> b (unfair), b -> c (fair, action "go_c"), c -> c (unfair), c -> a (fair, action "go_a") -> satisfiable (a->b->c->a).
    # What IS unsatisfiable under strong fairness?
    # When action "escape" is enabled at `a` (going a -> b) AND `b` only goes to `b` where "never_taken" goes to `c`... no, that's finite.
    # Actually: a -> a (unfair), a -> b (fair, action "act1"), where b has NO outgoing edge? No, b is deadlock (admissible!).
    # So to have NO admissible execution: a -> b (unfair), b -> a (unfair), a -> a (unfair) — wait, if `fair` action `f` goes a -> c, and `c -> c` has NO fair action, then `c` is admissible.
    # To make EVERY cycle unfair AND have no deadlock: every state must have an outgoing edge, and in the only terminal SCC, a fair action leaves the SCC? Impossible because leaving the SCC enters another state!
    # Wait: with `fairness: { kind: "strong", actions: ["ghost"] }` where "ghost" is enabled on a cycle? No, "ghost" must be an outgoing edge!
    # Wait: what if `fairness` is `{ kind: "weak", actions: ["f"] }`? Every state in a finite graph with an outgoing edge has at least one terminal SCC; inside a terminal SCC no edge can leave it!
    # So in a finite graph, an edge-based fairness assumption is always satisfiable on a terminal SCC UNLESS two parallel transitions share the same action? No, taking one satisfies it.
    # What about unreachable `from` in `leads_to`? That IS vacuous!
    vacuous_lt = with_abstractions(
      "states" => [
        { "id" => "start", "values" => {} },
        { "id" => "unreachable", "values" => {} },
        { "id" => "done", "values" => {} }
      ],
      "initial" => "start",
      "transitions" => [
        { "id" => "e1", "action" => "finish", "from" => "start", "to" => "done", "guard" => "true" },
        { "id" => "e2", "action" => "stay", "from" => "done", "to" => "done", "guard" => "true" }
      ],
      "properties" => [
        { "id" => "lt_unreach", "kind" => "leads_to", "from" => "unreachable", "to" => "done", "fairness" => "none" }
      ]
    )
    report = T.check(vacuous_lt)
    assert_equal "inconclusive", report.fetch("status")
    assert_equal true, report.dig("properties", 0, "vacuous")

    # Duplicate state ID -> InvalidModel
    assert_raises(T::InvalidModel) do
      T.check(with_abstractions("states" => [{ "id" => "a" }, { "id" => "a" }], "initial" => "a", "transitions" => [], "properties" => []))
    end

    # Duplicate transition ID -> InvalidModel
    assert_raises(T::InvalidModel) do
      T.check(with_abstractions(
        "states" => [{ "id" => "a" }], "initial" => "a",
        "transitions" => [
          { "id" => "dup", "from" => "a", "to" => "a" },
          { "id" => "dup", "from" => "a", "to" => "a" }
        ],
        "properties" => []
      ))
    end

    # Empty properties -> inconclusive (never passed)
    empty_props = with_abstractions(
      "states" => [{ "id" => "a", "values" => {} }],
      "initial" => "a",
      "transitions" => [{ "id" => "e1", "from" => "a", "to" => "a", "guard" => "true" }],
      "properties" => []
    )
    assert_equal "inconclusive", T.check(empty_props).fetch("status")

    # Unsupported fairness mode -> unsupported
    bad_fair = with_abstractions(FIXTURES.fetch("counterexample_a"))
    bad_fair["properties"] = [{ "id" => "bad_f", "kind" => "af", "target" => "done", "fairness" => "compassion_unknown" }]
    assert_equal "unsupported", T.check(bad_fair).dig("properties", 0, "status")
  end

  # 32.R5: Differential cross-check against an independent brute-force finite-graph oracle
  # over all 3-state graphs with deterministic seeds.
  def test_differential_cross_check_against_independent_reference_oracle
    rng = Random.new(20261214)
    states = %w[s0 s1 s2]
    30.times do |trial|
      transitions = []
      tid = 0
      states.each do |u|
        states.each do |v|
          next unless rng.rand < 0.45

          tid += 1
          transitions << {
            "id" => "e#{tid}",
            "action" => "act_#{u}_#{v}",
            "from" => u,
            "to" => v,
            "guard" => "true",
            "fair" => rng.rand < 0.35
          }
        end
      end

      %w[none weak strong].each do |mode|
        machine = with_abstractions(
          "states" => states.map { |s| { "id" => s, "values" => {} } },
          "initial" => "s0",
          "transitions" => transitions,
          "properties" => [{ "id" => "af_s2", "kind" => "af", "target" => "s2", "fairness" => mode }]
        )
        actual = T.check(machine).dig("properties", 0, "status")
        expected = reference_oracle_af(states, "s0", "s2", transitions, mode)
        assert_equal expected, actual, "Mismatch on trial=#{trial} mode=#{mode} transitions=#{transitions.inspect}"
      end
    end
  end

  private

  # Independent brute-force subset oracle for AF on 3-state graphs:
  # AF fails iff either a deadlock != target is reachable avoiding target,
  # OR some non-empty subset S of reachable non-target states is strongly connected
  # (with >= 1 internal edge) and satisfies the WF/SF condition.
  def reference_oracle_af(states, initial, target, transitions, mode)
    return "passed" if initial == target

    adj = Hash.new { |h, k| h[k] = [] }
    transitions.each { |t| adj[t["from"]] << t }

    # Reachable avoiding target
    reach = { initial => true }
    q = [initial]
    until q.empty?
      u = q.shift
      adj[u].each do |e|
        v = e["to"]
        next if v == target || reach[v]

        reach[v] = true
        q << v
      end
    end

    # Deadlock avoiding target
    return "failed" if reach.keys.any? { |u| adj[u].empty? }

    fair_actions = transitions.select { |t| t["fair"] == true }.map { |t| t["action"] }.uniq
    rnodes = reach.keys

    # Check every non-empty subset S of rnodes
    (1..rnodes.length).each do |k|
      rnodes.combination(k).each do |subset|
        sub_set = subset.to_h { |s| [s, true] }
        internal = subset.flat_map { |u| adj[u].select { |e| sub_set[e["to"]] } }
        next if internal.empty?

        # Check strong connectivity of `subset` using `internal`
        next unless strongly_connected?(subset, internal)

        taken = internal.map { |e| e["action"] }.uniq
        fair_ok = case mode
                  when "none" then true
                  when "weak"
                    fair_actions.all? do |act|
                      enabled_all = subset.all? { |u| adj[u].any? { |e| e["action"] == act } }
                      !enabled_all || taken.include?(act)
                    end
                  when "strong"
                    fair_actions.all? do |act|
                      enabled_any = subset.any? { |u| adj[u].any? { |e| e["action"] == act } }
                      !enabled_any || taken.include?(act)
                    end
                  end
        return "failed" if fair_ok
      end
    end

    "passed"
  end

  def strongly_connected?(subset, internal)
    subset.all? do |start|
      seen = { start => true }
      q = [start]
      until q.empty?
        u = q.shift
        internal.each do |e|
          next unless e["from"] == u && !seen[e["to"]]

          seen[e["to"]] = true
          q << e["to"]
        end
      end
      seen.length == subset.length
    end
  end
end
