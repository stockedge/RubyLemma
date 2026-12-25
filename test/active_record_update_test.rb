# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class ActiveRecordUpdateTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def replay(callback = "", unique: false, schema: "")
    Dir.mktmpdir do |dir|
      %w[Gemfile Gemfile.lock].each { |name| FileUtils.cp(File.join(ROOT, "rails_example", name), dir) }
      %w[config db].each { |name| Dir.mkdir(File.join(dir, name)) }
      File.write(File.join(dir, "config/environment.rb"), <<~APP)
        require "active_record"
        ActiveRecord::Base.establish_connection(ENV.fetch("DATABASE_URL"))
        class Reservation < ActiveRecord::Base
          validates :units, numericality: { only_integer: true, greater_than: 0, less_than_or_equal_to: 4 }
          #{callback}
        end
      APP
      File.write(File.join(dir, "db/schema.rb"), <<~SCHEMA)
        ActiveRecord::Schema.define do
          create_table :reservations do |t|
            t.integer :units, null: false
            t.boolean :closed, default: false
            t.timestamps
            #{'t.index :units, unique: true' if unique}
          end
        end
        #{schema}
      SCHEMA
      out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/replay_model_rules.rb"),
        "--root", dir, "--allow-execution", "--model", "Reservation", "--attributes", '{"units":2}')
      refute_empty out, err
      assert_empty Dir.glob(File.join(dir, "**/*.sqlite3"))
      return JSON.parse(out), status.exitstatus
    end
  end

  def test_real_database_keeps_rejected_updates_and_rolls_back_accepted_ones
    report, code = replay
    assert_equal 0, code
    transitions = report.fetch("update_probes")
    castable_probe_count = report.fetch("probes").count do |probe|
      probe.fetch("attribute") == "units" && [nil, 0, -1, 1, 3, 4, 5].include?(probe.fetch("input"))
    end
    assert_equal castable_probe_count, transitions.size
    [[0, false, 2], [1, true, 1], [4, true, 4], [5, false, 2], [nil, false, 2]].each do |units, saved, stored|
      row = transitions.find { |r| r["changes"] == { "units" => units } }
      assert_equal({ "units" => 2, "closed" => false }, row.fetch("before"))
      assert_equal saved, row["saved"]
      assert_equal stored, row.dig("after", "units")
      assert_equal row["expected_after"], row["after"]
      assert_equal row["before"], row["restored"]
      assert_equal true, row["rolled_back"]
    end
  end

  def ask(report, changes, kind = "point_observation", target: "update")
    Dir.mktmpdir do |dir|
      file = File.join(dir, "replay.json")
      File.write(file, JSON.generate(report))
      out, err, status = Open3.capture3(RbConfig.ruby, File.join(ROOT, "tools/spec_workflow.rb"), "ask",
        "--model-report", file, "--model", "Reservation", "--observed-target", target,
        "--input", JSON.generate(changes), "--question-kind", kind, chdir: dir)
      assert status.success?, err
      JSON.parse(out)
    end
  end

  def test_report_only_update_answer_checks_the_result_in_lean
    report, = replay
    accepted = ask(report, { units: 4 })
    assert_equal true, accepted["answer"]
    assert_equal 4, accepted.dig("next_state", "units")
    assert_equal "lean_checked", accepted.dig("trace_proof", "status")
    assert_equal "lean_checked", accepted.dig("update_proof", "status")
    assert_equal true, accepted.dig("update_proof", "agrees")
    assert_includes accepted.dig("update_proof", "lean_source"), "theorem recorded_update"
    rejected = ask(report, { units: 5 })
    assert_equal false, rejected["answer"]
    assert_equal 2, rejected.dig("next_state", "units")
    assert_equal true, rejected.dig("update_proof", "agrees")
    assert_equal "unsupported", ask(report, { units: 4.0 })["status"]
    assert_nil ask(report, { units: 4 }, "business_norm")["answer"]
    report["update_probes"].find { |r| r.dig("changes", "units") == 4 }["after"]["units"] = 99
    assert_equal "evidence_stale", ask(report, { units: 4 })["status"]
  end

  def test_observation_of_a_callback_is_distinct_from_the_predicted_update
    report, = replay("before_update { self.units = 3 if units == 4 }")
    observed = ask(report, { units: 4 })
    assert_equal true, observed["answer"]
    assert_equal 3, observed.dig("next_state", "units")
    assert_equal false, observed["persistence_matches"]
    assert_equal "lean_checked", observed.dig("update_proof", "status")
    assert_equal false, observed.dig("update_proof", "agrees")
    source = observed.dig("update_proof", "lean_source")
    _, _, status = Open3.capture3("lean", "--stdin", stdin_data: source.sub("= false := by decide", "= true := by decide"))
    refute status.success?
    assert_equal false, observed["normative_approved"]
  end

  def test_callback_rewriting_the_same_column_is_detected_after_reload
    report, code = replay("before_update { self.units = 3 if units == 4 }")
    assert_equal 1, code
    assert_equal "counterexample", report["status"]
    row = report.fetch("update_probes").find { |r| r.dig("changes", "units") == 4 }
    assert_equal true, row["saved"]
    assert_equal 4, row.dig("expected_after", "units")
    assert_equal 3, row.dig("after", "units")
    assert_equal 2, row.dig("restored", "units")
  end

  def test_second_database_write_is_visible_even_when_the_return_value_matches
    report, code = replay("after_update { self.class.where(id: id).update_all(closed: true) if units == 4 }")
    assert_equal 1, code
    assert_equal "counterexample", report["status"]
    row = report.fetch("update_probes").find { |r| r.dig("changes", "units") == 4 }
    assert_equal true, row.dig("after", "closed")
    assert_equal false, row.dig("restored", "closed")
  end

  def test_updates_distinguish_the_same_owner_from_a_conflicting_row
    ["", "validates :units, uniqueness: true"].each do |validator|
      report, code = replay(validator, unique: true)
      assert_equal 0, code
      rows = report.fetch("uniqueness_update_probes")
      same = rows.find { |probe| probe["case"] == "same_owner" }
      clash = rows.find { |probe| probe["case"] == "other_owner" }
      assert_equal true, same.fetch("saved")
      assert_equal false, clash.fetch("saved")
      assert_equal 2, clash.dig("changes", "units")
      refute_equal 2, clash.dig("before", "units")
      assert_equal clash.fetch("before"), clash["after"]
      assert_equal clash.fetch("before"), clash["restored"]
      assert_equal true, clash["rolled_back"]
      assert_equal 2, clash["count_before"]
      if validator.empty?
        assert_equal "ActiveRecord::RecordNotUnique", clash["exception"]
      else
        assert_includes clash.dig("errors", "units"), "taken"
      end
    end
  end

  def test_uniqueness_answers_are_bound_to_the_occupied_row_context
    report, = replay(unique: true)
    query = { "changes" => { "units" => 2 } }
    same = ask(report, query.merge("case" => "same_owner"), target: "uniqueness_update")
    other = ask(report, query.merge("case" => "other_owner"), target: "uniqueness_update")
    assert_equal true, same["answer"]
    assert_equal false, other["answer"]
    assert_equal true, other.dig("update_proof", "agrees")
    assert_equal "lean_checked", other.dig("update_proof", "status")
    assert_includes other.dig("update_proof", "lean_source"), "availableTo"
    assert_equal other["before"], other["next_state"]
    assert_equal "unsupported", ask(report, query, target: "uniqueness_update")["status"]
  end

  SIDE_TABLE = <<~SQL.freeze
    ActiveRecord::Base.connection.execute("CREATE TABLE audit_entries (payload TEXT, qty INTEGER)")
    ActiveRecord::Base.connection.execute("INSERT INTO audit_entries VALUES ('private-fixture', 5), ('private-fixture', 5)")
  SQL

  def test_external_table_rewrite_is_a_counterexample_and_is_rolled_back
    callback = 'after_update { self.class.connection.execute("UPDATE audit_entries SET qty = 7 WHERE rowid = 1") if units == 4 }'
    report, code = replay(callback, schema: SIDE_TABLE)
    assert_equal 1, code
    assert_equal "counterexample", report["status"]
    row = report.fetch("update_probes").find { |r| r.dig("changes", "units") == 4 }
    assert_equal row["expected_after"], row["after"]
    assert_equal row["count_before"], row["count_after"]
    assert_equal ["audit_entries"], row.fetch("changed_tables")
    refute_equal row["frame_before"], row["frame_after"]
    assert_equal row["frame_before"], row["frame_restored"]
    assert_equal true, row["rolled_back"]
    refute_includes report.to_json, "private-fixture"
    answer = ask(report, { units: 4 })
    assert_equal ["audit_entries"], answer["changed_tables"]
    assert_equal "lean_checked", answer.dig("update_proof", "status")
    assert_equal false, answer.dig("update_proof", "agrees")
  end

  def test_another_record_of_the_same_model_is_in_the_frame
    schema = <<~SQL
      ActiveRecord::Base.connection.execute("INSERT INTO reservations (units, created_at, updated_at) VALUES (1, CURRENT_TIMESTAMP, CURRENT_TIMESTAMP)")
    SQL
    callback = 'after_update { self.class.where.not(id: id).update_all(closed: true) if units == 4 }'
    report, code = replay(callback, schema: schema)
    assert_equal 1, code
    assert_equal "counterexample", report["status"]
    row = report.fetch("update_probes").find { |r| r.dig("changes", "units") == 4 }
    assert_equal ["reservations"], row["changed_tables"]
    assert_equal true, row["rolled_back"]
    assert_equal false, row.dig("after", "closed")
  end

  def test_temporary_external_write_reverted_before_return_has_no_net_effect
    callback = 'after_update { self.class.connection.execute("UPDATE audit_entries SET qty = 7"); self.class.connection.execute("UPDATE audit_entries SET qty = 5") }'
    report, code = replay(callback, schema: SIDE_TABLE)
    assert_equal 0, code
    assert_equal "matched_on_probes", report["status"]
    assert_equal ["update"], report.fetch("runtime_observed_callbacks").map { |row| row.fetch("chain") }
    assert_empty report.fetch("unsupported")
    assert report.fetch("limitations").any? { |item| item.include?("External I/O and unobserved inputs remain unverified") }
    assert report.fetch("update_probes").all? { |row| row["changed_tables"] == [] && row["frame_before"] == row["frame_after"] }
  end

  def test_after_commit_writes_are_checked_in_independent_disposable_databases
    callback = 'after_update_commit { self.class.connection.execute("INSERT INTO audit_entries VALUES (NULL, 1)") if units == 4 }'
    report, code = replay(callback, schema: SIDE_TABLE)
    assert_equal 1, code
    assert_equal "counterexample", report["status"]
    assert report["update_probes"].all? { |row| row["changed_tables"].empty? }
    committed = report.fetch("committed_updates")
    assert_equal report["update_probes"].size, committed.size
    assert_equal 1, committed.map { |row| row.fetch("frame_before") }.uniq.size
    affected = committed.select { |row| row["changed_tables"].any? }
    assert_equal [4], affected.map { |row| row.dig("changes", "units") }
    assert_equal ["audit_entries"], affected.first["changed_tables"]
    assert_equal 4, affected.first.dig("after", "units")
    refute affected.first.key?("rolled_back")
    evidence = ask(report, { units: 4 }, target: "committed_update")
    assert_equal ["audit_entries"], evidence["changed_tables"]
    postcommit = evidence.dig("update_proof", "lean_source")
    _, _, bad = Open3.capture3("lean", "--stdin", stdin_data: postcommit.sub("= false := by decide", "= true := by decide"))
    refute bad.success?
    assert_equal "lean_checked", evidence.dig("update_proof", "status")
    assert_equal false, evidence.dig("update_proof", "agrees")
    control = ask(report, { units: 1 }, target: "committed_update")
    assert_equal true, control.dig("update_proof", "agrees")
    assert_equal 1, control.dig("next_state", "units")
    report["committed_updates"].first["saved"] = true
    assert_equal "evidence_stale", ask(report, { units: 4 }, target: "committed_update")["status"]
    refute_includes report.to_json, "private-fixture"
  end

  def test_after_commit_exception_keeps_the_observed_database_change_unknown
    report, code = replay('after_update_commit { raise "post commit" if units == 4 }')
    assert_equal 1, code
    assert_equal "unknown", report["status"]
    row = report.fetch("committed_updates").find { |r| r.dig("changes", "units") == 4 }
    assert_equal "RuntimeError", row["exception"]
    assert_equal 4, row.dig("after", "units")
    assert_nil row["saved"]
    assert_nil ask(report, { units: 4 }, target: "committed_update")["answer"]
  end

  def test_sqlite_trigger_side_effect_is_detected_and_rolled_back
    trigger_schema = SIDE_TABLE + <<~'SQL'
      ActiveRecord::Base.connection.execute(<<~DDL)
        CREATE TRIGGER reservation_audit AFTER UPDATE OF units ON reservations
        WHEN NEW.units = 4
        BEGIN
          UPDATE audit_entries SET qty = 9;
        END;
      DDL
    SQL
    report, code = replay("", schema: trigger_schema)
    assert_equal 1, code
    assert_equal "counterexample", report["status"]
    row = report.fetch("update_probes").find { |r| r.dig("changes", "units") == 4 }
    assert_equal ["audit_entries"], row["changed_tables"]
    assert_equal row["frame_before"], row["frame_restored"]
    assert_equal true, row["rolled_back"]
  end

  def test_update_exception_cannot_count_as_validation_failure
    report, code = replay('before_update { raise "write failed" if units == 4 }')
    assert_equal 1, code
    assert_equal "unknown", report["status"]
    row = report.fetch("update_probes").find { |r| r.dig("changes", "units") == 4 }
    assert_nil row["saved"]
    assert_equal "RuntimeError", row["exception"]
    assert_equal true, row["rolled_back"]
  end
end
