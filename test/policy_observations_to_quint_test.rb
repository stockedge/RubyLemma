# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/policy_observations_to_quint"

class PolicyObservationsToQuintTest < Minitest::Test
  # 実在しない不一致を報告しないこと: 1 つの Quint モジュールに 144 行を詰めると評価器が
  # "recursion limit exceeded" で全行を失敗扱いにするため、行をチャンクに分けて検査する。
  def test_check_accepts_a_correct_expression_over_more_rows_than_one_quint_module_can_evaluate
    rows = Array.new(150) { |index| { "example" => "row#{index}", "values" => { "request_count" => index.to_s }, "result" => index >= 10 } }
    facts = { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }

    verdict = PolicyObservationsToQuint.check(facts, "request_count >= 10")

    assert_equal "consistent_with_observations", verdict.fetch("status"), verdict["detail"]
    assert_equal 150, verdict.fetch("rows_checked")
  end

  def test_check_reports_the_global_row_index_of_a_falsified_row_in_a_later_chunk
    rows = Array.new(100) { |index| { "example" => "row#{index}", "values" => { "request_count" => index.to_s }, "result" => index >= 10 } }
    rows[75] = rows[75].merge("result" => false)
    facts = { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }

    verdict = PolicyObservationsToQuint.check(facts, "request_count >= 10")

    assert_equal "falsified_by_observations", verdict.fetch("status")
    assert_equal [75], verdict.fetch("failing_rows").map { _1.fetch("row_index") }
  end

  def counting_facts(row_count, wrong_indexes)
    rows = Array.new(row_count) { |index| { "example" => "row#{index}", "values" => { "request_count" => index.to_s }, "result" => index >= 10 } }
    wrong_indexes.each { |index| rows[index] = rows[index].merge("result" => !rows[index].fetch("result")) }
    { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }
  end

  # CEGIS が最初の提案で必ず通る経路: 1 チャンクの大半が不一致でも、評価器の異常ではなく不一致として全行を報告する。
  def test_many_mismatches_in_one_chunk_are_all_reported_as_a_genuine_falsification
    wrong = (0...40).select { _1 % 4 != 3 } # 30 行
    verdict = PolicyObservationsToQuint.check(counting_facts(40, wrong), "request_count >= 10")

    assert_equal "falsified_by_observations", verdict.fetch("status"), verdict["detail"]
    assert_equal wrong, verdict.fetch("failing_rows").map { _1.fetch("row_index") }.sort
    assert_equal "agreed", verdict.fetch("cross_check")
  end

  def test_mismatches_spread_across_several_chunks_keep_their_global_row_indexes
    wrong = [3, 39, 40, 41, 79, 80, 99]
    verdict = PolicyObservationsToQuint.check(counting_facts(100, wrong), "request_count >= 10")

    assert_equal "falsified_by_observations", verdict.fetch("status"), verdict["detail"]
    assert_equal wrong, verdict.fetch("failing_rows").map { _1.fetch("row_index") }.sort
  end

  # 本物の不具合の再現: 1 モジュールに 144 行を詰めると Quint が "recursion limit exceeded" で全行を落とす。
  # これを「不一致」と読んではならない（正しい式を評価器の異常で反証してしまう）。
  def test_check_chunk_reports_evaluator_error_not_a_mismatch_when_quint_runs_out_of_recursion
    rows = Array.new(144) { |index| { "example" => "row#{index}", "values" => { "request_count" => index.to_s }, "result" => index >= 10 } }
    facts = { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }

    verdict = PolicyObservationsToQuint.check_chunk(facts, "request_count >= 10", quint_bin: "quint")

    assert_equal "evaluator_error", verdict.fetch("status")
    assert_match(/recursion limit/, verdict.fetch("detail"))
    assert_raises(PolicyObservationsToQuint::Error) { PolicyObservationsToQuint.assert_judged!(verdict) }
  end

  def test_a_genuine_mismatch_is_confirmed_by_the_independent_evaluator
    rows = Array.new(5) { |index| { "example" => "row#{index}", "values" => { "request_count" => index.to_s }, "result" => index >= 3 } }
    rows[2] = rows[2].merge("result" => true)
    facts = { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }

    verdict = PolicyObservationsToQuint.check(facts, "request_count >= 3")

    assert_equal "falsified_by_observations", verdict.fetch("status")
    assert_equal "agreed", verdict.fetch("cross_check")
    assert_equal [2], verdict.fetch("failing_rows").map { _1.fetch("row_index") }
  end

  def test_disagreement_between_quint_and_the_independent_evaluator_is_not_reported_as_a_verdict_on_the_expression
    rows = [{ "example" => "row0", "values" => { "request_count" => "1" }, "result" => true }]
    facts = { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }

    verdict = with_fake_quint("typecheck_ok_all_tests_pass") { |bin| PolicyObservationsToQuint.check(facts, "request_count >= 3", quint_bin: bin) }

    assert_equal "evaluator_disagreement", verdict.fetch("status")
    assert_equal [0], verdict.fetch("disagreeing_rows")
  end

  def test_timeout_is_neither_a_match_nor_a_mismatch
    rows = [{ "example" => "row0", "values" => { "request_count" => "1" }, "result" => true }]
    facts = { "variables" => [{ "name" => "request_count", "type" => "int", "nullable" => false }], "rows" => rows }

    verdict = with_env("QUINT_TIMEOUT_SECONDS" => "1") do
      with_fake_quint("test_hangs") { |bin| PolicyObservationsToQuint.check(facts, "request_count >= 1", quint_bin: bin) }
    end

    assert_equal "timeout", verdict.fetch("status")
  end

  def test_unsupported_syntax_for_the_independent_evaluator_is_reported_as_unchecked_not_as_agreed
    rows = [{ "example" => "row0", "values" => { "flag" => "true" }, "result" => true }]
    facts = { "variables" => [{ "name" => "flag", "type" => "bool", "nullable" => false }], "rows" => rows }

    verdict = PolicyObservationsToQuint.check(facts, "if (flag) true else false")

    assert_equal "consistent_with_observations", verdict.fetch("status")
    assert_match(/\Aunchecked: /, verdict.fetch("cross_check"))
  end

  # 真偽値だけの集合（is_published の射影）を Set[str] と誤分類すると、Lean などで型の合わない式を扱うことになる。
  def test_a_set_of_booleans_is_its_own_kind_and_an_empty_set_stays_an_integer_set
    assert_equal "set_bool", PolicyObservationsToQuint.scalar_kind({ "set" => [false] })
    assert_equal "set_bool", PolicyObservationsToQuint.scalar_kind({ "set" => [true, false] })
    assert_equal "set_int", PolicyObservationsToQuint.scalar_kind({ "set" => [] })
    assert_equal "set_str", PolicyObservationsToQuint.scalar_kind({ "set" => ["employed"] })
    assert_equal "Set(true, false)", PolicyObservationsToQuint.quint_literal({ "set" => [true, false] }, "set_bool")
    assert_equal "Set[bool]", PolicyObservationsToQuint.quint_type("set_bool")
  end

  private

  def with_env(overrides)
    saved = overrides.keys.to_h { [_1, ENV[_1]] }
    overrides.each { |key, value| ENV[key] = value }
    yield
  ensure
    saved.each { |key, value| ENV[key] = value }
  end

  # quint の代わりに固定の挙動を返すスクリプトを使い、評価器側の異常を再現する。
  def with_fake_quint(behavior)
    Dir.mktmpdir("fake-quint") do |directory|
      path = File.join(directory, "quint")
      File.write(path, <<~SH)
        #!/bin/sh
        case "$1" in
          typecheck) exit 0 ;;
          test) #{behavior == "test_hangs" ? "sleep 30" : "echo '  main'; echo '    ok observationsMatchTest passed 1 test(s)'; echo '    ok row0Test passed 1 test(s)'; exit 0"} ;;
        esac
      SH
      File.chmod(0o755, path)
      yield path
    end
  end
end
