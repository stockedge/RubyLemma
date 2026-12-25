# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenAuditTest < Minitest::Test
  ROOT = File.expand_path("fixtures/gen_extended/audit",__dir__)
  MODEL = File.join(ROOT,"model.json")
  def run_model(threads, values = {}, limit: 5000)
    RailsFormal::GenSchedule.new(values.merge("threads"=>threads), limit: limit).explore
  end

  def test_lock_and_memory_interleavings
    first = [["lock","a"],["lock","b"],["unlock","b"],["unlock","a"]]
    second = first.map { |op,k| [op, k == "a" ? "b" : "a"] }
    cycle = run_model([first,second])
    assert_equal "deadlock", cycle["reason"]
    assert_equal 2, cycle["trace"].length
    assert_equal "checked", run_model([first,first])["status"]
    op = [["read","count"],["inc",1],["write","count"]]
    values = {"memory"=>{"count"=>0}, "final"=>{"memory"=>{"count"=>2}}}
    assert_equal "stale_write", run_model([op,op],values)["reason"]
    guard = [["lock","a"],*op,["unlock","a"]]
    assert_equal "checked", run_model([guard,guard],values)["status"]
    assert_equal "state_limit", run_model([guard,guard],values,limit:1)["reason"]
    assert_raises(ArgumentError) { run_model([[["unsupported"]]]) }
    assert_equal "unknown", run_model([[["unlock","x"]]])["status"]
    assert_equal "unclosed_resource", run_model([[["lock","x"]],[["lock","x"]]])["reason"]
  end

  def test_job_outcomes
    jobs = {"jobs"=>["x"]}
    publish = [["enqueue","x"]]
    worker = [["attempt","x",["crash","ok"]],["attempt","x",["ok"]]]
    assert_equal "duplicate_effect", run_model([publish,worker],jobs)["reason"]
    assert_equal "lost_job", run_model([publish,[["once","x",["drop"]]]],jobs)["reason"]
    assert_equal "delivery_incomplete", run_model([publish,[["once","x",["retry"]]]],jobs)["reason"]
    assert_equal "checked", run_model([publish,worker.map { |_,k,out| ["once",k,out] }],jobs)["status"]
  end

  def test_committed_consistency
    data = {"db"=>{"a"=>4,"b"=>2}, "invariants"=>[[["a","b"],6]]}
    writes = [["db_add","a",-2],["db_add","b",2]]
    assert_equal "committed_invariant", run_model([writes],data)["reason"]
    assert_equal "checked", run_model([[["begin"],*writes,["commit"]]],data)["status"]
    assert_equal "checked", run_model([[["begin"],*writes,["rollback"]]],data.merge("final"=>{"db"=>data["db"]}))["status"]
    assert_equal "final_state", run_model([[["begin"],*writes,["commit"]]],data.merge("final"=>{"db"=>data["db"]}))["reason"]
  end

  def test_static_scan_does_not_execute_and_detects_bad_translation
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(%q{BEGIN { raise "executed" }; def f(x) = x - 1; eval("raise 'never'")}, "inline.rb")
    assert_equal 2, scan.units.size
    assert_equal 1, scan.proofs.size
    assert_equal RubyVM::INSTRUCTION_NAMES.sort, scan.coverage["catalog"].sort
    assert_equal "identical", scan.units.first.dig("binary_roundtrip","status")
    scan.proofs.first.last[-1] = "plus"
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan,dir)
      assert_equal "unknown", scan.proofs.first.first["status"]
    end
  end

  def test_rails_notifications_do_not_imply_external_delivery
    root = File.expand_path("../compound",ROOT)
    doc, code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
    assert_equal 0, code
    RailsFormal::GenAudit.summarize_events(doc)
    assert_equal 2, doc["deliveries"].size
    doc["deliveries"].each do |job|
      assert_equal [1,1,1,0], job.values_at("enqueues","starts","finishes","exceptions")
      assert_equal "unknown", job["guarantee"]
    end
    assert_operator doc["transactions"].fetch("commit"), :>=, 2
    refute doc["events"].any? { |e| e.key?("sql") }
  end

  def test_model_and_runtime_proofs
    Dir.mktmpdir do |dir|
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app",ROOT,"--runtime","--model",MODEL,"--out",dir])
      end
      report = JSON.parse(File.binread(File.join(dir,"audit.json")))
      assert_equal "unknown",report["whole_program"]
      assert_equal 4, report["unresolved_sites"]
      assert_equal "proved",report.dig("schedule","certificate","status")
      assert_equal 17,report.dig("schedule","states")
      assert_equal 25,report.dig("schedule","transitions")
      assert_equal "unknown",report["model_correspondence"]
      methods = report["units"].flat_map { |u| u["methods"] }
      assert_equal "unknown", methods.find { |m| m["kind"] == "matcher_block" && m["name"] == "has_digits" }.fetch("status")
      assert_equal %w[convert hidden scale], methods.select { |m| m["status"] == "proved" }.map { |m| m["name"] }.sort
      assert_equal 0,report.dig("runtime","exit_code")
      row = report.dig("runtime","events").find { |e| e["name"] == "has_digits" }
      assert_equal 15,row["actual"]
      assert_equal true,row["truthy"]
      assert_equal "unknown",row["semantics"]
      text = File.read(File.join(dir,"schedule.lean"),encoding:"UTF-8")
      bad = text.sub("[([12, 0], 12)]","[([12, 0], 13)]")
      refute_equal text,bad
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir,"corrupt.lean",bad)["status"]
    end
  end
end
