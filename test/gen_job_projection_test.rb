require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenJobProjectionTest < Minitest::Test
  MODEL = {"jobs"=>%w[a b], "job_classes"=>{"a"=>"Alpha","b"=>"Beta"},
    "threads"=>[[["enqueue","a"],["enqueue","b"],["once","a",%w[retry ok]],
                 ["once","a",["ok"]],["once","b",["ok"]]]]}
  def trace(*names)
    {"events"=>names.map { |name| {"event"=>"perform_start.active_job","job_class"=>name,
      "job_digest"=>name,"example"=>"spec"} },"examples"=>{"spec"=>"passed"},"errors"=>0,"truncated"=>false}
  end

  def project(doc)
    model = RailsFormal::GenSchedule.new(MODEL)
    assert_equal "checked",model.explore["status"]
    model.project_jobs(doc)
  end

  def test_attempt_order_and_retries
    assert_equal "compatible",project(trace("Alpha","Beta"))["status"]
    assert_equal "compatible",project(trace("Alpha","Alpha","Beta"))["status"]
    [%w[Beta Alpha],%w[Alpha Alpha Alpha Beta]].each do |names|
      assert_equal "mismatch",project(trace(*names))["status"]
    end
    assert_equal "unknown",project(trace("Alpha"))["status"]
    assert_equal "unknown",project(trace("Alpha","Beta").merge("truncated"=>true))["status"]
    doc = trace("Alpha","Alpha","Beta")
    doc["events"][1]["job_digest"] = "another"
    assert_equal "unknown",project(doc)["status"]
  end

  def test_binding_and_missing_runtime
    assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(MODEL.merge("job_classes"=>{"a"=>"X","b"=>"X"})) }
    assert_equal "unknown",project(nil)["status"]
    assert_equal "unknown",project(trace("Alpha","Beta","Unmapped"))["status"]
    assert_equal "unknown",project(trace("Alpha","Beta").merge("errors"=>1))["status"]
  end

  def test_live_rails_trace
    root = File.expand_path("fixtures/gen_extended/compound",__dir__)
    doc, code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
    assert_equal 0,code
    spec = {"jobs"=>["receipt"],"job_classes"=>{"receipt"=>"PostJob"},
      "threads"=>[[["enqueue","receipt"]],[["once","receipt",["ok"]]]]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000,doc)
      assert_equal "compatible",result.dig("projection","status")
      assert_equal 2,result.dig("projection","examples").size
      assert_equal "proved",result.dig("certificate","status")
      text = File.read(File.join(dir,"schedule.lean"),encoding:"UTF-8")
      assert_includes text,"theorem observedPath0"
      bad = text.sub("observedSteps0.flatten = [0]","observedSteps0.flatten = [1]")
      refute_equal text,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_order.lean",bad)["status"]
    end
  end
end
